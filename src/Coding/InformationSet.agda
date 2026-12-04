{-# OPTIONS --safe --without-K #-}
-- Information sets: a uniform message gives uniform, independent symbols.
--
-- Let enc : M → Aⁿ be a code over a finite alphabet A with q symbols,
-- and let s be a set of positions (a mask). Suppose codewords that agree
-- on s encode equivalent messages, and |M| = q^|s|: s is an information
-- set. Then, for every function E of the symbols on s (`Local s E`),
--   q^(n − |s|) · Σ_m E(enc m) = Σ_{w ∈ Aⁿ} E(w)            (`Code.uniform-on`).
-- So the restriction to s of the codeword of a uniform message is uniform.
--
-- An MDS code with q^K messages has every K-set of positions as an
-- information set. Then the same holds for every s with |s| ≤ K, with the
-- factor q^(n − K) (`MDS.uniform`), and the symbols on s are independent
-- and uniform (`MDS.independent`):
--   q^(n − K) · Σ_m Π_{j ∈ s} g_j(enc(m)_j) = Π_{j ∈ s} Σ_x g_j(x) · Π_{j ∉ s} q.
-- In the language of designs, the codewords of an MDS code form an
-- orthogonal array of strength K and index 1 (MacWilliams and Sloane,
-- The Theory of Error-Correcting Codes, 1977, Ch. 11).
--
-- Proof: count the pairs (m, w) with enc m agreeing with w on s in two
-- ways. Each codeword agrees with q^(n − |s|) words (`neighbours`); each
-- word agrees with at most one codeword (injectivity), hence, by the
-- equal totals, with exactly one (`Code.N-one`, the counting pigeonhole
-- principle `squeeze` of agda-probability `Probability.Finite`).
open import Level using (0ℓ)
open import Relation.Binary.Bundles using (Setoid)
open import Probability.Finite using (Finite)
module Coding.InformationSet {ℓ} {S : Setoid 0ℓ ℓ} (FA : Finite S) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _^_; _≤_; _∸_; z≤n; s≤s)
import Data.Nat.Properties as NP
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
import Data.Bool.Properties as BP
open import Data.Fin.Base as F using (Fin)
open import Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Data.List.Base using (List; length)
import Data.Vec.Relation.Binary.Pointwise.Inductive as PW
open PW using ([]; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Data.List.Relation.Unary.Any using (any?; satisfied)
open import Function.Base using (_∘_)
open import Relation.Nullary.Decidable using (Dec; yes; no; does)
import Relation.Binary.PropositionalEquality as P
open P using (_≡_; refl; cong; cong₂; subst)
open import Probability.FixedWeight using (count; count-cong; count-total; total; total-cong)
open import Probability.ListTotals using (total-scale; total-gated-constant)
open import Probability.Finite using (vectors; sum; sum-cong; sum-one; size; elements; sum-cons; vectors-size;
  product; sum-product; squeeze; total-swap; total-zero; total-one; count-absent; lookup-all; Respects)

open Setoid S using (Carrier; _≈_) renaming (refl to ≈-refl; sym to ≈-sym; trans to ≈-trans)
private
  module FA = Finite FA
open FA using (_≟_)

-- The alphabet size.
q : ℕ
q = FA.size

Word : ℕ → Set
Word = Vec Carrier

-- Words of length n, compared pointwise.
W : ∀ n → Finite (PW.setoid S n)
W = vectors FA

------------------------------------------------------------------------
-- Masks and agreement.

ones holes : ∀ {n} → Vec Bool n → ℕ
ones [] = 0
ones (b ∷ s) = (if b then 1 else 0) + ones s
holes [] = 0
holes (b ∷ s) = (if b then 0 else 1) + holes s

ones+holes : ∀ {n} (s : Vec Bool n) → ones s + holes s ≡ n
ones+holes [] = refl
ones+holes (true ∷ s) = cong suc (ones+holes s)
ones+holes (false ∷ s) = P.trans (NP.+-suc (ones s) (holes s)) (cong suc (ones+holes s))

ones-≤ : ∀ {n} (s : Vec Bool n) → ones s ≤ n
ones-≤ s = subst (ones s ≤_) (ones+holes s) (NP.m≤m+n (ones s) (holes s))

-- A symbol constraint at one position: equal if the position is in s.
gate : Bool → Carrier → Carrier → Bool
gate b x y = if b then does (x ≟ y) else true

-- u and v agree at the positions in s.
agree : ∀ {n} → Vec Bool n → Word n → Word n → Bool
agree [] [] [] = true
agree (b ∷ s) (x ∷ u) (y ∷ v) = gate b x y ∧ agree s u v

private
  ∧-intro : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
  ∧-intro refl refl = refl

  ∧-left : ∀ a {b} → a ∧ b ≡ true → a ≡ true
  ∧-left true _ = refl

  ∧-right : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧-right true e = e

  eq-true : ∀ {x y} → x ≈ y → does (x ≟ y) ≡ true
  eq-true {x} {y} x≈y with x ≟ y
  ... | yes _ = refl
  ... | no ¬p = ⊥-elim (¬p x≈y)

  true-eq : ∀ {x y} → does (x ≟ y) ≡ true → x ≈ y
  true-eq {x} {y} e with x ≟ y
  ... | yes p = p

  gate-refl : ∀ b {x y} → x ≈ y → gate b x y ≡ true
  gate-refl true x≈y = eq-true x≈y
  gate-refl false _ = refl

  gate-sym : ∀ b {x y} → gate b x y ≡ true → gate b y x ≡ true
  gate-sym true e = eq-true (≈-sym (true-eq e))
  gate-sym false _ = refl

  gate-trans : ∀ b {x y z} → gate b x y ≡ true → gate b y z ≡ true → gate b x z ≡ true
  gate-trans true e f = eq-true (≈-trans (true-eq e) (true-eq f))
  gate-trans false _ _ = refl

  -- Booleans with the same truth are equal.
  bool-ext : ∀ {a b} → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
  bool-ext {true} to from = P.sym (to refl)
  bool-ext {false} {true} to from = from refl
  bool-ext {false} {false} to from = refl

  -- A Boolean and a decision of an equivalent proposition.
  bool-does : ∀ {p} {X : Set p} b (d : Dec X) → (b ≡ true → X) → (X → b ≡ true) → b ≡ does d
  bool-does true (yes _) to from = refl
  bool-does true (no ¬x) to from = ⊥-elim (¬x (to refl))
  bool-does false (yes x) to from = from x
  bool-does false (no _) to from = refl

  does-true-eq : ∀ b → does (b BP.≟ true) ≡ b
  does-true-eq true = refl
  does-true-eq false = refl

agree-pointwise : ∀ {n} (s : Vec Bool n) {u v : Word n} → PW.Pointwise _≈_ u v → agree s u v ≡ true
agree-pointwise [] [] = refl
agree-pointwise (b ∷ s) (x≈y ∷ rest) = ∧-intro (gate-refl b x≈y) (agree-pointwise s rest)

agree-sym : ∀ {n} (s : Vec Bool n) {u v : Word n} → agree s u v ≡ true → agree s v u ≡ true
agree-sym [] {[]} {[]} e = refl
agree-sym (b ∷ s) {x ∷ u} {y ∷ v} e = ∧-intro (gate-sym b (∧-left (gate b x y) e)) (agree-sym s (∧-right (gate b x y) e))

agree-trans : ∀ {n} (s : Vec Bool n) {u v w : Word n} → agree s u v ≡ true → agree s v w ≡ true → agree s u w ≡ true
agree-trans [] {[]} {[]} {[]} e f = refl
agree-trans (b ∷ s) {x ∷ u} {y ∷ v} {z ∷ w} e f =
  ∧-intro (gate-trans b (∧-left (gate b x y) e) (∧-left (gate b y z) f))
    (agree-trans s (∧-right (gate b x y) e) (∧-right (gate b y z) f))

agree-congʳ : ∀ {n} (s : Vec Bool n) c {w w′ : Word n} → PW.Pointwise _≈_ w w′ → agree s c w ≡ agree s c w′
agree-congʳ s c w≋w′ = bool-ext (λ e → agree-trans s e (agree-pointwise s w≋w′))
  (λ e → agree-trans s e (agree-sym s (agree-pointwise s w≋w′)))

-- Agreement on s gives equivalent symbols at every position of s.
agree-lookup : ∀ {n} (s : Vec Bool n) {u v : Word n} → agree s u v ≡ true → ∀ j → lookup s j ≡ true → lookup u j ≈ lookup v j
agree-lookup (true ∷ s) {x ∷ u} {y ∷ v} e F.zero _ = true-eq (∧-left (does (x ≟ y)) e)
agree-lookup (b ∷ s) {x ∷ u} {y ∷ v} e (F.suc j) h = agree-lookup s (∧-right (gate b x y) e) j h

-- E depends only on the symbols at the positions in s.
Local : ∀ {n} → Vec Bool n → (Word n → ℕ) → Set
Local s E = ∀ u v → agree s u v ≡ true → E u ≡ E v

local-respects : ∀ {n} (s : Vec Bool n) {E} → Local s E → Respects (W n) E
local-respects s loc {u} {v} u≋v = loc u v (agree-pointwise s u≋v)

------------------------------------------------------------------------
-- Every word agrees on s with q^(n − |s|) words.

private
  count-all : ∀ {A : Set} (xs : List A) → count (λ _ → true) xs ≡ length xs
  count-all xs = P.trans (count-total (λ _ → true) xs) (total-one xs)

neighbours : ∀ {n} (s : Vec Bool n) (c : Word n) → sum (W n) (λ w → if agree s c w then 1 else 0) ≡ q ^ holes s
neighbours [] [] = refl
neighbours {suc n} (b ∷ s) (x ∷ c) = begin
  sum (W (suc n)) (λ w → if agree (b ∷ s) (x ∷ c) w then 1 else 0)
    ≡⟨ sum-cons FA n _ ⟩
  FA.sum (λ y → sum (W n) (λ w → if gate b x y ∧ agree s c w then 1 else 0))
    ≡⟨ FA.sum-cong (λ y → inner (gate b x y)) ⟩
  FA.sum (λ y → if gate b x y then q ^ holes s else 0)
    ≡⟨ total-gated-constant (gate b x) (q ^ holes s) FA.elements ⟩
  count (gate b x) FA.elements * q ^ holes s
    ≡⟨ last b ⟩
  q ^ holes (b ∷ s) ∎
  where
  open P.≡-Reasoning
  inner : ∀ a → sum (W n) (λ w → if a ∧ agree s c w then 1 else 0) ≡ (if a then q ^ holes s else 0)
  inner true = neighbours s c
  inner false = total-zero (elements (W n))
  last : ∀ b → count (gate b x) FA.elements * q ^ holes s ≡ q ^ holes (b ∷ s)
  last true = P.trans (cong (_* q ^ holes s) (FA.once x)) (NP.+-identityʳ (q ^ holes s))
  last false = cong (_* q ^ holes s) (count-all FA.elements)

------------------------------------------------------------------------
-- An information set.

-- Counting agreements between codewords and words, for any code.
module Agreement {ℓ′} {SM : Setoid 0ℓ ℓ′} (FM : Finite SM) {n} (enc : Setoid.Carrier SM → Word n) (s : Vec Bool n) where
  private
    module FM = Finite FM

  -- N(w) = #{m : enc m agrees with w on s}.
  N : Word n → ℕ
  N w = count (λ m → agree s (enc m) w) FM.elements

  -- Σ_w N(w)·E(w) = q^(n − |s|)·Σ_m E(enc m) for E local to s.
  double : ∀ E → Local s E → sum (W n) (λ w → N w * E w) ≡ q ^ holes s * FM.sum (λ m → E (enc m))
  double E loc = begin
    sum (W n) (λ w → N w * E w)
      ≡⟨ sum-cong (W n) (λ w → P.sym (total-gated-constant (λ m → agree s (enc m) w) (E w) FM.elements)) ⟩
    sum (W n) (λ w → FM.sum (λ m → if agree s (enc m) w then E w else 0))
      ≡⟨ total-swap (λ w m → if agree s (enc m) w then E w else 0) (elements (W n)) FM.elements ⟩
    FM.sum (λ m → sum (W n) (λ w → if agree s (enc m) w then E w else 0))
      ≡⟨ FM.sum-cong (λ m → sum-cong (W n) (λ w → gated (agree s (enc m) w) (λ a → P.sym (loc (enc m) w a)))) ⟩
    FM.sum (λ m → sum (W n) (λ w → if agree s (enc m) w then E (enc m) else 0))
      ≡⟨ FM.sum-cong (λ m → P.trans (total-gated-constant (λ w → agree s (enc m) w) (E (enc m)) (elements (W n)))
           (cong (_* E (enc m)) (P.trans (count-total _ (elements (W n))) (neighbours s (enc m))))) ⟩
    FM.sum (λ m → q ^ holes s * E (enc m))
      ≡⟨ total-scale (q ^ holes s) (λ m → E (enc m)) FM.elements ⟩
    q ^ holes s * FM.sum (λ m → E (enc m)) ∎
    where
    open P.≡-Reasoning
    gated : ∀ a {x y : ℕ} → (a ≡ true → x ≡ y) → (if a then x else 0) ≡ (if a then y else 0)
    gated true e = e refl
    gated false e = refl

  N-respects : Respects (W n) N
  N-respects w≋w′ = count-cong (λ m → agree-congʳ s (enc m) w≋w′) FM.elements

module Code {ℓ′} {SM : Setoid 0ℓ ℓ′} (FM : Finite SM) {n} (enc : Setoid.Carrier SM → Word n)
  (enc-cong : ∀ {m m′} → Setoid._≈_ SM m m′ → PW.Pointwise _≈_ (enc m) (enc m′))
  (s : Vec Bool n)
  (injective : ∀ {m m′} → agree s (enc m) (enc m′) ≡ true → Setoid._≈_ SM m m′)
  (messages : size FM ≡ q ^ ones s) where
  private
    module FM = Finite FM
  open Agreement FM enc s public

  -- A word that agrees with the codeword of m₀ agrees with no other.
  N-at : ∀ m₀ w → agree s (enc m₀) w ≡ true → N w ≡ 1
  N-at m₀ w a₀ = P.trans (count-cong (λ m → bool-does (agree s (enc m) w) (m₀ FM.≟ m) (to m) (from m)) FM.elements)
    (FM.once m₀)
    where
    to : ∀ m → agree s (enc m) w ≡ true → Setoid._≈_ SM m₀ m
    to m a = injective (agree-trans s a₀ (agree-sym s a))
    from : ∀ m → Setoid._≈_ SM m₀ m → agree s (enc m) w ≡ true
    from m e = agree-trans s (agree-sym s (agree-pointwise s (enc-cong e))) a₀

  N-≤ : ∀ w → N w ≤ 1
  N-≤ w with any? (λ m → agree s (enc m) w BP.≟ true) FM.elements
  ... | yes hit = NP.≤-reflexive (N-at _ w (proj₂ (satisfied hit)))
  ... | no miss = subst (_≤ 1) (P.sym (P.trans (count-cong (λ m → P.sym (does-true-eq (agree s (enc m) w))) FM.elements)
      (count-absent (λ m → agree s (enc m) w BP.≟ true) FM.elements miss))) z≤n

  -- Σ_w N(w) = q^(n − |s|)·|M| = qⁿ = Σ_w 1, with N ≤ 1: so N = 1.
  N-one : ∀ w → N w ≡ 1
  N-one w with lookup-all ones-list (Finite.listed (W n) w)
    where
    totals : sum (W n) N ≡ sum (W n) (λ _ → 1)
    totals = begin
      sum (W n) N                          ≡⟨ sum-cong (W n) (λ w → P.sym (NP.*-identityʳ (N w))) ⟩
      sum (W n) (λ w → N w * 1)            ≡⟨ double (λ _ → 1) (λ _ _ _ → refl) ⟩
      q ^ holes s * FM.sum (λ _ → 1)       ≡⟨ cong (q ^ holes s *_) (P.trans FM.sum-one messages) ⟩
      q ^ holes s * q ^ ones s             ≡⟨ P.sym (NP.^-distribˡ-+-* q (holes s) (ones s)) ⟩
      q ^ (holes s + ones s)               ≡⟨ cong (q ^_) (P.trans (NP.+-comm (holes s) (ones s)) (ones+holes s)) ⟩
      q ^ n                                ≡⟨ P.sym (P.trans (sum-one (W n)) (vectors-size FA n)) ⟩
      sum (W n) (λ _ → 1) ∎
      where open P.≡-Reasoning
    ones-list = squeeze N-≤ (elements (W n)) totals
  ... | w′ , one , w≋w′ = P.trans (N-respects w≋w′) one

  -- A uniform message gives a uniform restriction to s.
  uniform-on : ∀ E → Local s E → q ^ holes s * FM.sum (λ m → E (enc m)) ≡ sum (W n) E
  uniform-on E loc = P.trans (P.sym (double E loc))
    (sum-cong (W n) (λ w → P.trans (cong (_* E w) (N-one w)) (NP.+-identityʳ (E w))))

------------------------------------------------------------------------
-- MDS codes.

-- s ⊆ s′.
Sub : ∀ {n} → Vec Bool n → Vec Bool n → Set
Sub [] [] = ⊤
Sub (a ∷ s) (b ∷ s′) = (a ≡ true → b ≡ true) × Sub s s′

agree-sub : ∀ {n} {s s′ : Vec Bool n} → Sub s s′ → ∀ {u v} → agree s′ u v ≡ true → agree s u v ≡ true
agree-sub {s = []} {[]} _ {[]} {[]} e = refl
agree-sub {s = a ∷ s} {b ∷ s′} (ab , sub) {x ∷ u} {y ∷ v} e =
  ∧-intro (at a b ab (∧-left (gate b x y) e)) (agree-sub sub (∧-right (gate b x y) e))
  where
  at : ∀ a b → (a ≡ true → b ≡ true) → gate b x y ≡ true → gate a x y ≡ true
  at true true _ g = g
  at true false ab _ with () ← ab refl
  at false b _ _ = refl

local-sub : ∀ {n} {s s′ : Vec Bool n} {E} → Sub s s′ → Local s E → Local s′ E
local-sub sub loc u v e = loc u v (agree-sub sub e)

-- Every mask with at most K ≤ n positions extends to one with exactly K.
extend : ∀ {n} (s : Vec Bool n) K → ones s ≤ K → K ≤ n → Σ (Vec Bool n) (λ s′ → Sub s s′ × ones s′ ≡ K)
extend [] zero _ _ = [] , tt , refl
extend (true ∷ s) (suc K) (s≤s o) (s≤s k) with extend s K o k
... | s′ , sub , e = true ∷ s′ , ((λ _ → refl) , sub) , cong suc e
extend {suc n} (false ∷ s) K o k with K NP.≤? n
... | yes K≤n with extend s K o K≤n
...   | s′ , sub , e = false ∷ s′ , ((λ ()) , sub) , e
extend {suc n} (false ∷ s) K o k | no K≰n with extend s n (ones-≤ s) NP.≤-refl
... | s′ , sub , e = true ∷ s′ , ((λ _ → refl) , sub) , P.trans (cong suc e) (NP.≤-antisym (NP.≰⇒> K≰n) k)

module MDS {ℓ′} {SM : Setoid 0ℓ ℓ′} (FM : Finite SM) {n} (enc : Setoid.Carrier SM → Word n)
  (enc-cong : ∀ {m m′} → Setoid._≈_ SM m m′ → PW.Pointwise _≈_ (enc m) (enc m′))
  (K : ℕ) (K≤n : K ≤ n) (messages : size FM ≡ q ^ K)
  (information : ∀ (s : Vec Bool n) → ones s ≡ K → ∀ {m m′} → agree s (enc m) (enc m′) ≡ true → Setoid._≈_ SM m m′) where
  private
    module FM = Finite FM

  uniform : ∀ (s : Vec Bool n) → ones s ≤ K → ∀ E → Local s E → q ^ (n ∸ K) * FM.sum (λ m → E (enc m)) ≡ sum (W n) E
  uniform s o E loc = go (extend s K o K≤n)
    where
    go : Σ (Vec Bool n) (λ s′ → Sub s s′ × ones s′ ≡ K) → q ^ (n ∸ K) * FM.sum (λ m → E (enc m)) ≡ sum (W n) E
    go (s′ , sub , e) = subst (λ h → q ^ h * FM.sum (λ m → E (enc m)) ≡ sum (W n) E) gaps
      (Code.uniform-on FM enc enc-cong s′ (information s′ e) (P.trans messages (cong (q ^_) (P.sym e))) E (local-sub sub loc))
      where
      gaps : holes s′ ≡ n ∸ K
      gaps = P.sym (P.trans (cong (_∸ K) (P.sym (ones+holes s′))) (P.trans (cong (λ o → o + holes s′ ∸ K) e) (NP.m+n∸m≡n K (holes s′))))

  -- Π_{j ∈ s} g_j(w_j).
  masked : Vec Bool n → (Fin n → Carrier → ℕ) → Word n → ℕ
  masked s g w = product FA (λ j → if lookup s j then g j (lookup w j) else 1)

  private
    product-cong : ∀ {k} {h h′ : Fin k → ℕ} → (∀ j → h j ≡ h′ j) → product FA h ≡ product FA h′
    product-cong {zero} e = refl
    product-cong {suc k} e = cong₂ _*_ (e F.zero) (product-cong (e ∘ F.suc))

    factor : ∀ b {x y : ℕ} → (b ≡ true → x ≡ y) → (if b then x else 1) ≡ (if b then y else 1)
    factor true e = e refl
    factor false e = refl

    masked-local : ∀ s g → (∀ j → Respects FA (g j)) → Local s (masked s g)
    masked-local s g resp u v e = product-cong (λ j → factor (lookup s j) (λ h → resp j (agree-lookup s e j h)))

    sum-gate : ∀ b (g : Carrier → ℕ) → FA.sum (λ x → if b then g x else 1) ≡ (if b then FA.sum g else q)
    sum-gate true g = refl
    sum-gate false g = FA.sum-one

  -- The symbols at |s| ≤ K positions are independent and uniform.
  independent : ∀ (s : Vec Bool n) → ones s ≤ K → ∀ g → (∀ j → Respects FA (g j)) →
    q ^ (n ∸ K) * FM.sum (λ m → masked s g (enc m)) ≡ product FA (λ j → if lookup s j then FA.sum (g j) else q)
  independent s o g resp = P.trans (uniform s o (masked s g) (masked-local s g resp))
    (P.trans (sum-product FA n (λ j x → if lookup s j then g j x else 1))
      (product-cong (λ j → sum-gate (lookup s j) (g j))))
