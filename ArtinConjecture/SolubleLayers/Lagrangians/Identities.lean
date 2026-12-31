import ArtinConjecture.SolubleLayers.Lagrangians.WickSystems
namespace ArtinSoluble.T
open Finset
variable {ι A : Type} [CommRing A]

abbrev red (n : ℕ) : A →+* A ⧸ Ideal.span {(n : A)} := Ideal.Quotient.mk _

structure IsMatrices [DecidableEq ι] (n r : ℕ) (Δ : Set (Equiv.Perm ι)) (D D' : Finset ι → A) (M M' : Matrix ι ι A) : Prop where
  alt : IsAlt M
  alt' : IsAlt M'
  det : ∀ J : Finset ι, (n : A) ∣ D J - D ∅ * (M.submatrix ((↑) : J → ι) (↑)).det
  det' : ∀ J : Finset ι, (n : A) ∣ D' J - D' ∅ * (M'.submatrix ((↑) : J → ι) (↑)).det
  two : ∀ i j, i ≠ j → D {i, j} = D ∅ * M i j ^ 2
  two' : ∀ i j, i ≠ j → D' {i, j} = D' ∅ * M' i j ^ 2
  minors : ∀ k, r < k → ∀ a b : Fin k → ι, (n : A) ∣ ((M - M').submatrix a b).det
  inv : ∀ δ ∈ Δ, ∀ i j, M (δ i) (δ j) = M i j ∧ M' (δ i) (δ j) = M' i j

def HasMatrices [DecidableEq ι] (n r : ℕ) (Δ : Set (Equiv.Perm ι)) (𝔓 : Ideal A) (D D' : Finset ι → A) : Prop :=
  ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : ValuationRing V) (f : A →+* V),
    Function.Injective f ∧ (IsLocalRing.maximalIdeal V).comap f = 𝔓 ∧
    ∃ M M' : Matrix ι ι V, IsMatrices n r Δ (f ∘ D) (f ∘ D') M M'

variable [LinearOrder ι]

end ArtinSoluble.T
