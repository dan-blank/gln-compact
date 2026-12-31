import AbelianVarieties.PadicPeriodBound.GradedLattices.Part01
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Atoms.PointedResidues
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ValuedLattices.LeastNormPoint
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LawsAtPrimes.NearUniformRows

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices.Ar
open AbcFoundations HCone HeightLimitLattices
universe u v
open Setup Classical HeightLimitLattices.Nm
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith} {s ρ : ℕ} {D : Rd S s}
  (Λ : Long D ρ) {F : Type} [Field F]

theorem gradedDist_smul {L : Type} [RkLat L] (c : ℕ → L) (n) (t : ℝ≥0) (x y) : dG c n (t • x) (t • y) = t * dG c n x y := by
  unfold dG; split_ifs
  · rw [Gr.LengthPreservingMonotoneMap.smul, Gr.LengthPreservingMonotoneMap.smul, HCone.dist_smul]
  · rw [mul_zero]
instance : NeZero Λ.l := ⟨by have := Λ.two; omega⟩
end PeriodBoundGradedLattices.Ar
