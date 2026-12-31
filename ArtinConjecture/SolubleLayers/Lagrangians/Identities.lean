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

structure KatzPair (n r : ℕ) (P P' : Finset ι → A) : Prop where
  sys : IsSystem P
  sys' : IsSystem P'
  wick : Wick (red n ∘ P)
  wick' : Wick (red n ∘ P')
  rank : Within r (red n ∘ P') (red n ∘ P)

structure Triple (n r d : ℕ) (P P' F : Finset ι → A) : Prop extends KatzPair n r P P' where
  sysF : IsSystem F
  cross : Within d (red n ∘ F) (red n ∘ P)
  cross' : Within (r - d) (red n ∘ F) (red n ∘ P')

def HasThreeRoots (n r d : ℕ) (e : ι → ℤˣ) (D D' Db : Finset ι → A) : Prop :=
  ∃ P P' F : Finset ι → A, Triple n r d P P' F ∧
    ∀ J, P J ^ 2 = D J ∧ P' J ^ 2 = D' J ∧ F J ^ 2 = (∏ q ∈ J, (e q : ℤ)) • Db J

end ArtinSoluble.T
