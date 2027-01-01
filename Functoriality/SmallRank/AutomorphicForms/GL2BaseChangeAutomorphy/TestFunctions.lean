import Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.VoronoiTateStatement
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
import Functoriality.SmallRank.Adeles.ThetaSums.MirabolicUnfolding
import Functoriality.SmallRank.LFunctions.EulerProducts.ProductHaarMeasure
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Functoriality.SmallRank.Adeles.ThetaSums.FiniteFourierTransform
import Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.StrongMultiplicityOne
import Functoriality.SmallRank.Parts.Part04
import Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.PolynomialSections
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.Analysis
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GammaFactorGrowth
import Functoriality.SmallRank.LFunctions.RankinSelbergPoles.SeparationOfVariables
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.LocalMatching
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
import Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.InductionStatement
import Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Functoriality.SmallRank.LFunctions.TateThesis.ComplexPrincipalSeries
import Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.UnitaryDatum
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
import Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
section
open Filter Topology Set Complex
noncomputable section
namespace CyclicBaseChange.E.AutomorphyTestFunctions
open CyclicBaseChange.L.PhragmenLindelofStrip SymplecticTransfer.HeightCountXiIntegral LocalFactorsTheory
theorem strip {R K : ℝ} (hR : 0 < R) (g : ℂ → ℂ) (D : ℕ) (hg : Differentiable ℂ g) (hP : ExpStrips g)
    (hK : 0 ≤ K) (hD : (2 : ℝ) ^ D ≤ K)
    (hb : ∀ s : ℂ, |s.re - 1 / 2| = R → ‖g s‖ ≤ K * (1 + |s.im|) ^ D) {s : ℂ}
    (h1 : 1 / 2 - R ≤ s.re) (h2 : s.re ≤ 1 / 2 + R) :
    ‖g s‖ ≤ K ^ 2 * ‖s + ((R + 1 : ℝ) : ℂ)‖ ^ D := by
  have hp : 0 < ‖s + ((R + 1 : ℝ) : ℂ)‖ ^ D := pow_pos (lt_of_lt_of_le one_pos (one_le_w h1)) D
  rw [← div_le_iff₀ hp, ← norm_pow, ← norm_div]
  obtain ⟨f, hfdef⟩ : ∃ f : ℂ → ℂ, ∀ z, f z = g z / (z + ((R + 1 : ℝ) : ℂ)) ^ D := ⟨_, fun _ => rfl⟩
  have hfe : f = fun z => g z / (z + ((R + 1 : ℝ) : ℂ)) ^ D := funext hfdef
  rw [← hfdef]
  have hdiff : ∀ z : ℂ, 1 / 2 - R ≤ z.re → DifferentiableAt ℂ f z := fun z hz => by
    rw [hfe]
    exact (hg z).fun_div ((differentiableAt_id.add_const _).fun_pow D) (pow_ne_zero _ (w_ne hz))
  have hcl : closure (re ⁻¹' Ioo (1 / 2 - R) (1 / 2 + R)) ⊆ {z : ℂ | 1 / 2 - R ≤ z.re} :=
    closure_minimal (fun z hz => le_of_lt hz.1) (isClosed_le continuous_const continuous_re)
  have hfd : DiffContOnCl ℂ f (re ⁻¹' Ioo (1 / 2 - R) (1 / 2 + R)) :=
    DifferentiableOn.diffContOnCl fun z hz => (hdiff z (hcl hz)).differentiableWithinAt
  have hc : 0 < Real.pi / (4 * R) := by positivity
  have hlt : Real.pi / (4 * R) < Real.pi / (1 / 2 + R - (1 / 2 - R)) := by
    have : 1 / 2 + R - (1 / 2 - R) = 2 * R := by ring
    rw [this]
    exact div_lt_div_of_pos_left Real.pi_pos (by positivity) (by linarith)
  have hB : ∃ c < Real.pi / (1 / 2 + R - (1 / 2 - R)), ∃ B,
      f =O[comap (_root_.abs ∘ im) atTop ⊓ 𝓟 (re ⁻¹' Ioo (1 / 2 - R) (1 / 2 + R))]
        fun z ↦ Real.exp (B * Real.exp (c * |z.im|)) := by
    obtain ⟨C, N, C0, N0, hC⟩ := hP (1 / 2 - R) (1 / 2 + R)
    obtain ⟨c, hcc⟩ : ∃ c, c = Real.pi / (4 * R) := ⟨_, rfl⟩
    rw [← hcc] at hc hlt
    refine ⟨c, hlt, N / c, ?_⟩
    refine Asymptotics.IsBigO.of_bound C ?_
    refine eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_)
    have hz1 : 1 / 2 - R ≤ z.re := le_of_lt hz.1
    have hz2 : z.re ≤ 1 / 2 + R := le_of_lt hz.2
    have e1 : N * |z.im| ≤ N / c * Real.exp (c * |z.im|) := by
      have := Real.add_one_le_exp (c * |z.im|)
      calc N * |z.im| = N / c * (c * |z.im|) := by field_simp
        _ ≤ _ := by gcongr; linarith
    rw [Real.norm_eq_abs, Real.abs_exp]
    calc ‖f z‖ ≤ ‖g z‖ := by rw [hfdef]; exact quot_le g D hz1
      _ ≤ _ := hC z hz1 hz2
      _ ≤ _ := by gcongr
  have ha : ∀ z : ℂ, z.re = 1 / 2 - R → ‖f z‖ ≤ K ^ 2 := fun z hz => by
    have e : 1 / 2 - R - 1 / 2 = -R := by ring
    rw [hfdef]
    exact quot_bd g D hz.ge hK hD (hb z (by rw [hz, e, abs_neg, abs_of_pos hR]))
  have hbb : ∀ z : ℂ, z.re = 1 / 2 + R → ‖f z‖ ≤ K ^ 2 := fun z hz => by
    have e : 1 / 2 + R - 1 / 2 = R := by ring
    rw [hfdef]
    exact quot_bd g D (by rw [hz]; linarith) hK hD (hb z (by rw [hz, e, abs_of_pos hR]))
  exact PhragmenLindelof.vertical_strip hfd hB ha hbb h1 h2
variable {J : Type} [Fintype J]
end CyclicBaseChange.E.AutomorphyTestFunctions
end
end
