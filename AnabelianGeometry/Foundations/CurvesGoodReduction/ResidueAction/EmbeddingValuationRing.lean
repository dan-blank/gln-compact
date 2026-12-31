import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.AlmostAllPlacesStatement
import AnabelianGeometry.Foundations.CurvesGoodReduction.Tower.Defs
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.ValuationSubringExtension
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.FromGaussRing

noncomputable section

namespace PadicSections
namespace V

open B

theorem TowRedPtC_res {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K) :
    IsAlgClosed (IsLocalRing.ResidueField O) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hirr
  have hl : p ∈ Polynomial.lifts (IsLocalRing.residue O) :=
    (Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ IsLocalRing.residue_surjective p)
  obtain ⟨P, hPm, hPd, hPmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hp
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  have hdeg : (P.map (algebraMap O K)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective hinj, hPd]
    exact fun h => hirr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.2 h)
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg
  rw [Polynomial.IsRoot, Polynomial.eval_map] at hα
  have hint : IsIntegral O α := ⟨P, hPmon, hα⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨IsLocalRing.residue O y, ?_⟩
  have h0 : Polynomial.eval y P = 0 := by
    apply hinj
    rw [map_zero, ← Polynomial.eval₂_at_apply]
    exact hα
  rw [← hPm, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]

end V
end PadicSections
