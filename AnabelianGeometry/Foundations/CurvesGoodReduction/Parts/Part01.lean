import Mathlib
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.OrderOfPower
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.DecompositionFieldValues
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.ArchimedeanAlgebraicExtension
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.PlacesAbove
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.RootsOfUnity
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.GaloisModule.ContinuousDeckTransformation
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.TateModule
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.Representation
import AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.EmbeddingValuationRing
import AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.ReductionDegreeZero
import AnabelianGeometry.Foundations.CurvesGoodReduction.KummerTheory.PlacesCharZero
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace V

open B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem TowResRd_val (V : HPlace k F) (hV : V.deg = 1) {a : F} (ha : a ∈ V.1) :
    ∃ c : k, IsValueAtPlace V a c := by
  unfold HPlace.deg at hV
  let one : V.ring := ⟨1, V.1.one_mem⟩
  have hne : (Submodule.Quotient.mk one : V.ring ⧸ (V.max).comap V.ring.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    intro h
    have h' : V.1.valuation (1 : F) < 1 := h
    simp at h'
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hV
    (Submodule.Quotient.mk (⟨a, ha⟩ : V.ring))
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  have h2 : V.1.valuation (c • (1 : F) - a) < 1 := hc
  rw [Algebra.smul_def, mul_one] at h2
  unfold IsValueAtPlace
  rw [← Valuation.map_neg, neg_sub]
  exact h2

end

end V
end PadicSections
