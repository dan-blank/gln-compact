import Mathlib

namespace PadicSections
namespace G

open Polynomial

variable (PP : ValuationSubring (AlgebraicClosure ℚ))

theorem isAlgClosed_residueField_algebraicClosure_rat : IsAlgClosed (IsLocalRing.ResidueField PP) := by
  apply IsAlgClosed.of_exists_root
  intro f hf hirr
  obtain ⟨g, hgmap, hgdeg, hgmon⟩ := lifts_and_degree_eq_and_monic
    (mem_lifts_of_surjective IsLocalRing.residue_surjective f) hf
  have hdeg : (g.map (algebraMap PP (AlgebraicClosure ℚ))).degree ≠ 0 := by
    rw [hgmon.degree_map, hgdeg]
    exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ hdeg
  have hint : IsIntegral PP z := ⟨g, hgmon, by rwa [IsRoot, eval_map] at hz⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨IsLocalRing.residue PP y, ?_⟩
  have h0 : eval y g = 0 := by
    apply FaithfulSMul.algebraMap_injective PP (AlgebraicClosure ℚ)
    rw [map_zero, ← eval₂_hom, ← eval_map]
    exact hz
  rw [← hgmap, eval_map, eval₂_hom, h0, map_zero]
  
theorem charP_residueField_of_valuation_lt_one {p : ℕ} (hp : p.Prime)
    (hPP : PP.valuation (p : AlgebraicClosure ℚ) < 1) :
    CharP (IsLocalRing.ResidueField PP) p := by
  rw [CharP.charP_iff_prime_eq_zero hp]
  have hm : ((p : PP)) ∈ IsLocalRing.maximalIdeal PP := by
    rw [ValuationSubring.valuation_lt_one_iff]; simpa using hPP
  have := (IsLocalRing.residue_eq_zero_iff _).mpr hm
  simpa using this

end G
end PadicSections
