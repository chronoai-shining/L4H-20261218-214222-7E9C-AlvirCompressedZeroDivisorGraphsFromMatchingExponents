import Mathlib

open scoped BigOperators

universe u v w

def Alvir.annihilatorSet {R : Type*} [CommRing R] (a : R) : Set R :=
  {b | a * b = 0}

/-- A vertex is identified by the common annihilator of its nonzero zero-divisors. -/
def Alvir.compressedVertices (R : Type*) [CommRing R] : Type _ :=
  {A : Set R // ∃ a : R, a ≠ 0 ∧ (∃ b : R, b ≠ 0 ∧ a * b = 0) ∧
    A = Alvir.annihilatorSet a}

/-- Distinct classes are adjacent when a pair of representatives has product zero. -/
def Alvir.compressedAdjacent (R : Type*) [CommRing R]
    (A B : Alvir.compressedVertices R) : Prop :=
  A ≠ B ∧ ∃ a b : R,
    A.val = Alvir.annihilatorSet a ∧ B.val = Alvir.annihilatorSet b ∧ a * b = 0

def Alvir.compressedGraphIso (R : Type u) (S : Type v) [CommRing R] [CommRing S] : Prop :=
  ∃ f : Alvir.compressedVertices R ≃ Alvir.compressedVertices S,
    ∀ A B, Alvir.compressedAdjacent R A B ↔ Alvir.compressedAdjacent S (f A) (f B)

/-- A set union of principal ideals, expressed by divisibility. -/
def Alvir.principalCover {D : Type*} [CommRing D] {Λ : Type*}
    (I : Ideal D) (a : Λ → D) : Prop :=
  ∀ x : D, x ∈ I ↔ ∃ α : Λ, a α ∣ x

def Alvir.irreducibleFactorizations {D : Type*} [CommRing D] {Λ : Type*}
    {size : Λ → ℕ} (p : (α : Λ) → Fin (size α) → D) : Prop :=
  (∀ α i, Irreducible (p α i)) ∧
    (∀ α i j, i ≠ j → ¬ Associated (p α i) (p α j))

/-- Rachael Alvir, arXiv:1508.02432v1, Conjecture 14, with the graph defined on page 1. -/
def wishpool_target_prop : Prop :=
  ∀ (D₁ : Type u) (D₂ : Type v)
    [CommRing D₁] [IsDomain D₁] [UniqueFactorizationMonoid D₁]
    [CommRing D₂] [IsDomain D₂] [UniqueFactorizationMonoid D₂],
    ∀ (I₁ : Ideal D₁) (I₂ : Ideal D₂),
      I₁ ≠ ⊥ → I₂ ≠ ⊥ → I₁ ≠ ⊤ → I₂ ≠ ⊤ → ¬ I₁.IsMaximal → ¬ I₂.IsMaximal →
      ∀ (Λ : Type w) (size : Λ → ℕ) (s : (α : Λ) → Fin (size α) → ℕ)
        (p : (α : Λ) → Fin (size α) → D₁) (q : (α : Λ) → Fin (size α) → D₂),
        (∀ α k, 0 < s α k) →
        Alvir.irreducibleFactorizations p → Alvir.irreducibleFactorizations q →
        Alvir.principalCover I₁ (fun α => ∏ k : Fin (size α), p α k ^ s α k) →
        Alvir.principalCover I₂ (fun α => ∏ k : Fin (size α), q α k ^ s α k) →
        Alvir.compressedGraphIso (D₁ ⧸ I₁) (D₂ ⧸ I₂)
