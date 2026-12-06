{-# OPTIONS --safe --without-K #-}
-- Scan the finite binary space, extending an avoiding subspace whenever
-- a word is outside its sum with the forbidden set.
-- Constructive maximal-subspace argument for Lemma 3 of
-- https://eprint.iacr.org/2025/648.
open import Data.Nat.Base using (ℕ)
open import Coding.Binary using (Word; _≐_; _⊞_; zero)
import Relation.Nullary.Decidable
module Coding.GilbertConstruction {n : ℕ} (D : Word n → Set)
  (D? : ∀ a → Relation.Nullary.Decidable.Dec (D a))
  (D-respects : ∀ {a b} → a ≐ b → D a → D b) (D-zero : D zero) where

open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Nullary.Negation using (¬_)
open import Data.Empty using (⊥-elim)
open import Data.Bool.Base using (false; _xor_)
import Data.Bool.Properties as B
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there; any?; satisfied)
open import Data.List.Membership.Propositional using (_∈_; lose)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans; sym)
import Data.Vec.Base as V
import Data.Vec.Properties as VP
import Data.Fin.Properties as F
open import Coding.SyndromeSearch using (Bits; words; listed)
open import Coding.SubspaceExtension using (Subspace; module Extend)

record Code : Set₁ where
  field
    carrier : Word n → Set
    space : Subspace carrier
    member? : ∀ a → Dec (carrier a)
    avoids : ∀ a → carrier a → D a → a ≐ zero

Covered : Code → Word n → Set
Covered s v = Σ (Word n) (λ c → Code.carrier s c × D (v ⊞ c))

private
  pair? : ∀ {A B : Set} → Dec A → Dec B → Dec (A × B)
  pair? (yes a) (yes b) = yes (a , b)
  pair? (no na) _ = no (λ p → na (proj₁ p))
  pair? _ (no nb) = no (λ p → nb (proj₂ p))

  cancel : ∀ a b → (a xor b) xor b ≡ a
  cancel a b = trans (B.xor-assoc a b b)
    (trans (cong (a xor_) (B.xor-same b)) (B.xor-identityʳ a))

covered? : ∀ s v → Dec (Covered s v)
covered? s v with any? (λ c → pair? (Code.member? s (V.lookup c)) (D? (v ⊞ V.lookup c))) (words n)
... | yes found with satisfied found
...   | c , cc , dc = yes (V.lookup c , cc , dc)
covered? s v | no absent = no (λ { (c , cc , dc) → absent
  (lose (listed (V.tabulate c))
    (Subspace.respects (Code.space s) (λ i → sym (VP.lookup∘tabulate c i)) cc ,
     D-respects (λ i → cong (v i xor_) (sym (VP.lookup∘tabulate c i))) dc)) })

module Add (s : Code) (v : Word n) (outside : ¬ Covered s v) where
  module E = Extend (Code.carrier s) (Code.space s) v

  private
    decision : ∀ w → Dec (E.Carrier w)
    decision w with Code.member? s w | Code.member? s (w ⊞ v)
    ... | yes cw | _ = yes (inj₁ cw)
    ... | no _ | yes shifted = yes (inj₂ ((w ⊞ v) , shifted , λ i → sym (cancel (w i) (v i))))
    ... | no nw | no ns = no λ where
      (inj₁ cw) → nw cw
      (inj₂ (c , cc , eq)) → ns (Subspace.respects (Code.space s)
        (λ i → sym (trans (cong (_xor v i) (eq i)) (cancel (c i) (v i)))) cc)

  code : Code
  code = record { carrier = E.Carrier ; space = E.subspace ; member? = decision
                ; avoids = E.avoids D D-respects (Code.avoids s) outside }

record Step (s : Code) (v : Word n) : Set₁ where
  field
    next : Code
    grows : ∀ a → Code.carrier s a → Code.carrier next a
    hit : Covered next v

advance : ∀ s v → Step s v
advance s v with covered? s v
... | yes hit = record { next = s ; grows = λ a ca → ca ; hit = hit }
... | no outside = record { next = Add.code s v outside ; grows = λ a → inj₁
                         ; hit = v , Extend.new-vector (Code.carrier s) (Code.space s) v ,
                           D-respects (λ i → sym (B.xor-same (v i))) D-zero }

record Result (s : Code) (todo : List (Bits n)) : Set₁ where
  field
    final : Code
    includes : ∀ a → Code.carrier s a → Code.carrier final a
    covers : ∀ v → v ∈ todo → Covered final (V.lookup v)

scan : ∀ s todo → Result s todo
scan s [] = record { final = s ; includes = λ a ca → ca ; covers = λ v () }
scan s (v ∷ vs) with advance s (V.lookup v)
... | step with scan (Step.next step) vs
...   | rest = record { final = Result.final rest
                     ; includes = λ a ca → Result.includes rest a (Step.grows step a ca)
                     ; covers = covered }
  where
  covered : ∀ a → a ∈ (v ∷ vs) → Covered (Result.final rest) (V.lookup a)
  covered .v (here refl) with Step.hit step
  ... | c , cc , dc = c , Result.includes rest c cc , dc
  covered a (there mem) = Result.covers rest a mem

initial : Code
initial = record
  { carrier = λ a → a ≐ zero
  ; space = record { contains-zero = λ i → refl
                   ; respects = λ eq az i → trans (sym (eq i)) (az i)
                   ; closed = λ az bz i → Relation.Binary.PropositionalEquality.cong₂ _xor_ (az i) (bz i) }
  ; member? = λ a → F.all? (λ i → B._≟_ (a i) false)
  ; avoids = λ a az _ → az }

constructed : Code
constructed = Result.final (scan initial (words n))

coverage : ∀ v → Covered constructed v
coverage v with Result.covers (scan initial (words n)) (V.tabulate v) (listed (V.tabulate v))
... | c , cc , dc = c , cc , D-respects (λ i → cong (_xor c i) (VP.lookup∘tabulate v i)) dc
