import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.AlmostAllPlacesStatement
import AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.Defs
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.ValuationSubringExtension
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.FromGaussRing
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

noncomputable section

namespace PadicSections
namespace V

open B

theorem TowResFinA_val1 {K F : Type} [Field K] [Field F] [Algebra K F] (V : HPlace K F)
    (hV : V.deg = 1) (f : F) (hf : f ∈ V.1) :
    ∃ c : K, V.1.valuation (f - algebraMap K F c) < 1 := by
  have h1 : (Submodule.Quotient.mk (⟨1, V.1.one_mem⟩ : V.ring) :
      V.ring ⧸ (V.max).comap V.ring.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    show ¬ V.1.valuation 1 < 1
    simp
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ h1).mp hV
    (Submodule.Quotient.mk (⟨f, hf⟩ : V.ring))
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap] at hc
  have hc' : V.1.valuation (c • (1 : F) - f) < 1 := hc
  rw [Algebra.smul_def, mul_one, ← Valuation.map_neg, neg_sub] at hc'
  exact hc'


end V
end PadicSections
