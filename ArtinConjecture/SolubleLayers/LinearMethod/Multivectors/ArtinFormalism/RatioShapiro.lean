import ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.MultivectorDefs
import ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Boundary.Analytic
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundaryValues
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Density
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Shapiro
noncomputable section
namespace ArtinSoluble.L.Multivectors.ArtinFormalismRatio
open Filter Topology Chars
open Blk (H twist IsSec Off Frame Conj ofChar Weil)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G G' I : Type} [CommGroup G] [TopologicalSpace G] [CommGroup G'] [TopologicalSpace G']
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)]
  {β : Blocks N A K} {loc : ∀ v, (K v)ˣ →ₜ* G} {E : Edge p G} {Z Z' : Set (Chars G C)} {f f' Θ Θ' : Chars G C → A}

section
variable {K K' : PField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] K'] {δ δ' : Kˣ →ₜ* Aˣ} {η η' : K'ˣ →ₜ* Aˣ} {s s' : Weil p}
open Blk (recip weil)

variable (K) in
theorem two_half [HasQuad K] : 2 * half K = Module.finrank ℚ_[p] K := by simpa using Fintype.card_of_bijective (enum_bijective K).1
end

variable [IsFiniteZpModule p G] (hp : p ≠ 2)
include hp

variable {V₁ : Type} [Fintype V₁] {K₁ : V₁ → PField p} [∀ v, FiniteDimensional ℚ_[p] (K₁ v)] [∀ v, HasQuad (K₁ v)] {b : V₁ → V} {s : V₁ → Weil p}
  (hj : ∀ w, ∃ j : K (b w) →ₐ[ℚ_[p]] K₁ w, (∀ x : K (b w), Blk.gal (s w) x = j x) ∧ ∀ σ : Emb p (K₁ w), side (σ.comp j) = side σ) 
  {δ₁ : Chars G C → Blocks N A K₁} (Fr : ∀ v, Frame (K v)) (Fr₁ : ∀ v, Frame (K₁ v)) {n : ℕ}
include hj

end ArtinSoluble.L.Multivectors.ArtinFormalismRatio
