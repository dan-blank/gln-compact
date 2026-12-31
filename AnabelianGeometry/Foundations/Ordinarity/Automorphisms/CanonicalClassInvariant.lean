import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne
import AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.GaloisEquivariance
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces
import AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelStatements
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem inL_push_map (β : ConstantPreservingAut₃ k F) {D : HDiv k F} {f : F} (hf : InL D f) :
    InL (HDiv.push β D) (β.σ f) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push β V = W := ⟨_, HPlace.push_inv β W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_le_iff, map_zpow₀, RingEquiv.symm_apply_apply, map_zpow₀]
  exact hf V _ (IsUnif.of_push β V ht)

theorem divisor_push_inv_push₄ (β : ConstantPreservingAut₃ k F) (D : HDiv k F) :
    HDiv.push (ConstantPreservingAut₃.inv β) (HDiv.push β D) = D := by
  ext V
  conv_lhs => rw [← HPlace.inv_push β V]
  rw [HDiv.push_apply, HDiv.push_apply]

theorem divisor_deg_eq_sum_of_place_deg_one₂ (hdeg : ∀ V : HPlace k F, V.deg = 1) (E : HDiv k F) :
    HDiv.deg E = E.sum (fun _ a => a) := by
  unfold HDiv.deg
  exact Finsupp.sum_congr fun V _ => by rw [hdeg V]; simp

theorem divisor_deg_push_of_place_deg_one (hdeg : ∀ V : HPlace k F, V.deg = 1) (β : ConstantPreservingAut₃ k F) (E : HDiv k F) :
    HDiv.deg (HDiv.push β E) = HDiv.deg E := by
  rw [divisor_deg_eq_sum_of_place_deg_one₂ hdeg, divisor_deg_eq_sum_of_place_deg_one₂ hdeg]
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

theorem divisor_eq_zero_of_nonneg_of_deg_eq_zero₇ (hdeg : ∀ V : HPlace k F, V.deg = 1) {E : HDiv k F} (hE : 0 ≤ E)
    (h0 : HDiv.deg E = 0) : E = 0 := by
  rw [divisor_deg_eq_sum_of_place_deg_one₂ hdeg, Finsupp.sum] at h0
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun V _ => by simpa using hE V)).1 h0
  ext V
  by_contra hV
  exact (Finsupp.mem_support_iff.1 (Finsupp.mem_support_iff.2 hV)) (h V (Finsupp.mem_support_iff.2 hV))

end

end O
end PadicSections
