import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StatementComparison
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StandardModule
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Functoriality.SmallRank.RealGroups.LanglandsClassification.RealExistence
import Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped Classical ComplexConjugate ContDiff
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open AdelicSymplecticBasics (Pl Fv)
def Bdd : Prop := ∀ (K : Type) [Field K] [NumberField K] (π : Cusp K (Fin 2)), π.Unitary → ∀ ψ ∈ π.fin, ψ ≠ 0 → IsAdelicCuspFormGLTwo ψ
def Equiv : Prop := AutomorphicTensorProduct.In → ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k],
  (RamanujanAll k ∧ SelbergReal k ∧ SelbergComplex k) ↔ ∀ π : UC k, π.1.1 = 2 → TotallyRealAndCMFunctoriality.Tempered π
end GT
end
end
section
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
namespace GT.Bd
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
theorem radial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : E → ℂ} {L : E → E →L[ℝ] ℂ}
    (hw : ∀ Y s, HasDerivAt (fun s : ℝ => w (s • Y)) (L (s • Y) Y) s) (hL : ContinuousAt L 0) :
    HasFDerivAt w (L 0) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.1 hL c hc
  filter_upwards [Metric.ball_mem_nhds 0 δ0] with Y hY
  have d : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => w (s • Y) - (s : ℝ) • L 0 Y)
      (L (s • Y) Y - L 0 Y) (Set.Icc 0 1) s := fun s _ =>
    ((hw Y s).sub (by simpa using (hasDerivAt_id s).smul_const (L 0 Y))).hasDerivWithinAt
  have b : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖L (s • Y) Y - L 0 Y‖ ≤ c * ‖Y‖ := fun s hs => by
    have h1 : dist (s • Y) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
      have := mem_ball_zero_iff.1 hY
      nlinarith [norm_nonneg Y, hs.2]
    have h2 := hδ h1
    rw [dist_eq_norm] at h2
    rw [← _root_.sub_apply]
    exact ((L (s • Y) - L 0).le_opNorm Y).trans (mul_le_mul_of_nonneg_right h2.le (norm_nonneg _))
  have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le d b
    (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one)
  simpa [sub_sub, add_comm] using this
variable {𝕜 : Type} [RCLike 𝕜]
abbrev MM (𝕜 : Type) := Fin 2 → Fin 2 → 𝕜
def ex (y : MM 𝕜) : MM 𝕜 := fun a b => NormedSpace.exp (Matrix.of y) a b
end GT.Bd
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace GT.HeckeCosetMatrices
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt IntegralGLSubgroup IsIntegralMatrix₃ mem_integralGL_iff_norm_det norm_add_le_of_le_local norm_sub_le_of_le_local integralGLSubgroup_open)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {ι : Type} [Fintype ι]
def al (ϖ : (Fv K v)ˣ) (b : ι → Fv K v) : Option ι → G2 (Fv K v) :=
  fun o => o.elim (diag 1 ϖ) fun i => n (b i) * diag ϖ 1
variable {ϖ : (Fv K v)ˣ} {b : ι → Fv K v}
end GT.HeckeCosetMatrices
end
end
