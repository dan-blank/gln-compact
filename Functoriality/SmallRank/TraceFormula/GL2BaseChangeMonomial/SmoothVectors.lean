import Functoriality.SmallRank.TraceFormula.GL2BaseChangeMonomial.Statement
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.ProductFunctions
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerCompleteness
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace CyclicBaseChange.E
namespace SmoothVectorCosetAverage
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (mN)
variable {K : Type} [Field K] [NumberField K] {k : ℕ} {v : Pl K}
abbrev LocalGL₅ (v : Pl K) (k : ℕ) : Type := GLv (Fin k) v
def IsUnipotentInvariantFiniteTorusSupport (f : LocalGL₅ v k → ℂ) : Prop := Continuous f ∧ (∀ u, SymplecticTransfer.UniT u → ∀ g, f (u * g) = f g) ∧
  ∃ T : Set (Fin k → ℤ), T.Finite ∧ ∀ μ ∉ T, ∀ κ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k), f (SymplecticTransfer.tμ k v μ * κ) = 0
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem IsUnipotentInvariantFiniteTorusSupport.int {f : LocalGL₅ v k → ℂ} (h : IsUnipotentInvariantFiniteTorusSupport f) : Integrable f (mN k v) := by
  obtain ⟨c, n, T, hT, z⟩ := h
  refine ⟨c.aestronglyMeasurable, ?_⟩
  have := SymplecticTransfer.integralGLSubgroup_compact (v := v) (ι := Fin k)
  have cs : CompactSpace (SymplecticTransfer.IntegralGLSubgroup v (Fin k)) := isCompact_iff_compactSpace.1 this
  show ∫⁻ a, ‖f a‖ₑ ∂(mN k v) < ⊤
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.lm (fun y => ‖f y‖ₑ) c.enorm.measurable]
  rw [tsum_eq_sum (s := hT.toFinset) fun μ hμ => by
    have : ∀ κ : SymplecticTransfer.IntegralGLSubgroup v (Fin k), ‖f (SymplecticTransfer.tμ k v μ * κ.1)‖ₑ = 0 := fun κ => by
      rw [z μ (by simpa using hμ) κ.1 κ.2]; simp
    simp [this]]
  refine ENNReal.sum_lt_top.2 fun μ _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have i : Integrable (fun κ : SymplecticTransfer.IntegralGLSubgroup v (Fin k) => f (SymplecticTransfer.tμ k v μ * κ.1)) (SymplecticTransfer.normalizedHaar (SymplecticTransfer.IntegralGLSubgroup v (Fin k)) Set.univ) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  exact i.2
set_option backward.isDefEq.respectTransparency false in
theorem unipotentQuotientIntegral_add {f g : LocalGL₅ v k → ℂ} (hf : IsUnipotentInvariantFiniteTorusSupport f) (hg : IsUnipotentInvariantFiniteTorusSupport g) :
    intN (fun x => f x + g x) = intN f + intN g := by
  have : Integrable (fun x => f x + g x) (mN k v) := hf.int.add hg.int
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ this (hf.1.add hg.1), LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ hf.int hf.1, LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ hg.int hg.1, integral_add hf.int hg.int]
set_option backward.isDefEq.respectTransparency false in
theorem unipotentQuotientIntegral_smul {f : LocalGL₅ v k → ℂ} (hf : IsUnipotentInvariantFiniteTorusSupport f) (c : ℂ) : intN (fun x => c * f x) = c * intN f := by
  have : Integrable (fun x => c * f x) (mN k v) := hf.int.const_mul c
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ this (continuous_const.mul hf.1), LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ hf.int hf.1, integral_const_mul]
set_option backward.isDefEq.respectTransparency false in
theorem unipotentQuotientIntegral_mul_right {f : LocalGL₅ v k → ℂ} (hf : IsUnipotentInvariantFiniteTorusSupport f) (g : LocalGL₅ v k) : intN (fun x => f (x * g)) = intN f := by
  have c : Continuous fun x => f (x * g) := hf.1.comp (continuous_mul_const g)
  have i : Integrable (fun x => f (x * g)) (mN k v) := by
    refine ⟨c.aestronglyMeasurable, ?_⟩
    show ∫⁻ a, ‖f (a * g)‖ₑ ∂(mN k v) < ⊤
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.lintegral_mN_mul_right (f := fun y => ‖f y‖ₑ) hf.1.enorm.measurable (fun u hu y => by rw [hf.2.1 u hu]) g]
    exact hf.int.2
  rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ i c, LocalHarmonicAnalysis.MirabolicRankinSelberg.quotientIntegral_eq_integral₂ hf.int hf.1]
  exact LocalHarmonicAnalysis.MirabolicRankinSelberg.int_inv hf.1 hf.2.1 g
end SmoothVectorCosetAverage
end CyclicBaseChange.E
end
end
