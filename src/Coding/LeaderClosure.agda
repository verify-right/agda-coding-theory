{-# OPTIONS --safe --without-K #-}
-- Binary coset leaders under weight-then-lexicographic order form a
-- downward-closed set (Peterson–Weldon, Error-Correcting Codes).
-- Constructive counterpart of isUpperSet_lexCosetErrorSet in PaperLib.
open import Data.Nat.Base using (ℕ)
open import Coding.Binary using (Matrix; apply-cong; syndrome-add)
module Coding.LeaderClosure {m n} (H : Matrix m n) where

open import Coding.SyndromeSearch using (Bits; module Table)
open Table H
import Coding.WeightLex as L
open import Data.Bool.Base using (_xor_; false; true)
open import Data.Vec.Base as V using ([]; _∷_; zipWith)
import Data.Vec.Properties as VP
open import Data.Product.Base using (Σ; _,_; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; trans; sym; subst)
open import Relation.Binary.Bundles using (TotalOrder)

private
  add : ∀ a b → syndrome (zipWith _xor_ a b) ≡ zipWith _xor_ (syndrome a) (syndrome b)
  add a b = trans (VP.tabulate-cong point) (VP.tabulate∘lookup target)
    where
    target = zipWith _xor_ (syndrome a) (syndrome b)
    point : ∀ i → _ ≡ V.lookup target i
    point i = trans (apply-cong H _ _ (λ j → VP.lookup-zipWith _xor_ j a b) i)
      (trans (syndrome-add H (V.lookup a) (V.lookup b) i)
        (trans (cong₂ _xor_ (sym (VP.lookup∘tabulate _ i)) (sym (VP.lookup∘tabulate _ i)))
               (sym (VP.lookup-zipWith _xor_ i (syndrome a) (syndrome b)))))

IsLeader : Bits n → Set
IsLeader e = Minimum.leader (syndrome e) ≡ e

downward : ∀ {a b e} → L.Split a b e → IsLeader e → IsLeader a
downward {a} {b} {e} split fixed = L.injective z a (proj₂ (TotalOrder.antisym L.order lo hi))
  where
  z = Minimum.leader (syndrome a)
  lo = Minimum.Ranked.optimal a refl
  same : syndrome (zipWith _xor_ z b) ≡ syndrome e
  same = trans (add z b) (trans (cong (λ u → zipWith _xor_ u (syndrome b)) (Minimum.represents a refl))
    (trans (sym (add a b)) (cong syndrome (L.join split))))
  hi = L.strip split z (subst (λ u → L.rank u L.≼ L.rank (zipWith _xor_ z b)) fixed
    (Minimum.Ranked.optimal (zipWith _xor_ z b) same))

-- A coordinatewise subset gives the disjoint split used above.
subset-downward : ∀ a e → (∀ i → V.lookup a i ≡ true → V.lookup e i ≡ true) → IsLeader e → IsLeader a
subset-downward a e incl = downward (proj₂ (split a e incl))
  where
  open import Data.Fin.Base as F using ()
  open import Data.Empty using (⊥-elim)
  split : ∀ {k} (x y : Bits k) → (∀ i → V.lookup x i ≡ true → V.lookup y i ≡ true) →
    Σ (Bits k) (λ b → L.Split x b y)
  split [] [] inc = [] , L.nil
  split (false ∷ x) (false ∷ y) inc with split x y (λ i → inc (F.suc i))
  ... | b , p = false ∷ b , L.off p
  split (false ∷ x) (true ∷ y) inc with split x y (λ i → inc (F.suc i))
  ... | b , p = true ∷ b , L.right p
  split (true ∷ x) (true ∷ y) inc with split x y (λ i → inc (F.suc i))
  ... | b , p = false ∷ b , L.left p
  split (true ∷ x) (false ∷ y) inc with () ← inc F.zero refl
