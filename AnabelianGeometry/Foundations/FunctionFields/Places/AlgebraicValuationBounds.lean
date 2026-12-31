import Mathlib
import AnabelianGeometry.Foundations.FunctionFields.KummerCover.PointStatements

open Polynomial

namespace PadicSections
namespace H

variable {E : Type} [Field E] (O : ValuationSubring E)

theorem isAlgClosed_residueField_valuationSubring₆ [IsAlgClosed E] : IsAlgClosed (IsLocalRing.ResidueField O) := by
  apply IsAlgClosed.of_exists_root
  intro f hf hirr
  have hl : f ∈ Polynomial.lifts (IsLocalRing.residue O) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact IsLocalRing.residue_surjective _
  obtain ⟨g, hgf, hgd, hgm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hf
  have hfd : 0 < f.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hirr)
  have hdeg : (g.map (algebraMap O E)).degree ≠ 0 := by
    rw [degree_eq_natDegree (hgm.map _).ne_zero, hgm.natDegree_map, hgd]
    exact_mod_cast hfd.ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (g.map (algebraMap O E)) hdeg
  have hai : IsIntegral O a := ⟨g, hgm, by rw [← eval_map]; exact ha⟩
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hai
  have h0 : eval b g = 0 := by
    apply IsFractionRing.injective O E
    rw [map_zero, ← eval₂_hom, ← eval_map, hb]
    exact ha
  refine ⟨IsLocalRing.residue O b, ?_⟩
  rw [← hgf, eval_map, eval₂_hom, h0, map_zero]

end H
end PadicSections
