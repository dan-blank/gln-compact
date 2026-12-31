import Mathlib
import AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.Squarefree

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

theorem smooth_generic_fibre_of_good_reduction {Om : Type u} [Field Om] [IsAlgClosed Om] {O : ValuationSubring Om}
    {fO : O[X]} {g : ℕ} (h : HasHyperellipticGoodReduction O fO g) : KSmooth (fO.map (algebraMap O Om)) g := by
  obtain ⟨hg, h2, hd, hsq, hd2⟩ := h
  have hinj : Function.Injective (algebraMap O Om) := IsFractionRing.injective O Om
  refine ⟨hg, ?_, squarefree_map_of_good_reduction O fO g hd hsq hd2, ?_⟩
  · have h3 := h2.map (algebraMap O Om)
    rw [map_ofNat] at h3
    exact h3.ne_zero
  · rw [natDegree_map_eq_of_injective hinj]
    have := (natDegree_map_le (f := IsLocalRing.residue O) (p := fO))
    omega

end K
end PadicSections

end
