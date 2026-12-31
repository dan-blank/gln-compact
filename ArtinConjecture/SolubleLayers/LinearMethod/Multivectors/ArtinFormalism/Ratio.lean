import ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.ArtinFormalism.RatioProducts
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Chars
open Blk (H twist IsSec Off Frame Conj ofChar Weil)
variable {p : ℕ} [Fact p.Prime] {N : ℕ} {C A G G' I : Type} [CommGroup G] [TopologicalSpace G] [CommGroup G'] [TopologicalSpace G']
  [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
  {V : Type} [Fintype V] {K : V → PField p} [∀ v, FiniteDimensional ℚ_[p] (K v)] [∀ v, HasQuad (K v)]
  {β : Blocks N A K} {loc : ∀ v, (K v)ˣ →ₜ* G} {E : Edge p G} {Z Z' : Set (Chars G C)} {f f' Θ Θ' : Chars G C → A}
  [IsFiniteZpModule p G]

instance ArtinFormalismRatio.neZero_N (W : Basic) : NeZero W.N := ⟨Nat.succ_ne_zero _⟩

end ArtinSoluble.L.Multivectors
