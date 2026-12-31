import Mathlib

noncomputable section

universe u

namespace PadicSections
namespace V

theorem isUnit_of_inv_mem_valuationSubring {K : Type u} [Field K] (A : ValuationSubring K) (a : A) (ha : (a : K) ≠ 0)
    (hi : (a : K)⁻¹ ∈ A) : IsUnit a :=
  ⟨⟨a, ⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ ha), Subtype.ext (inv_mul_cancel₀ ha)⟩, rfl⟩

theorem ne_zero_and_inv_mem_of_isUnit {K : Type u} [Field K] (A : ValuationSubring K) (a : A) (h : IsUnit a) :
    (a : K) ≠ 0 ∧ (a : K)⁻¹ ∈ A := by
  obtain ⟨w, rfl⟩ := h
  have h1 : ((w : A) : K) * ((w⁻¹ : Aˣ) : A) = 1 := by
    rw [← Subring.coe_mul, Units.mul_inv]
    rfl
  refine ⟨left_ne_zero_of_mul_eq_one h1, ?_⟩
  rw [inv_eq_of_mul_eq_one_right h1]
  exact (w⁻¹ : Aˣ).1.2

variable {L E : Type u} [Field L] [Field E] [Algebra L E]

def ComapValuationSubringInclusion (O : ValuationSubring E) : O.comap (algebraMap L E) →+* O :=
  (algebraMap L E).restrict (O.comap (algebraMap L E)) O fun _ hx => ValuationSubring.mem_comap.1 hx

instance isLocalHom_comapInclusion (O : ValuationSubring E) : IsLocalHom (ComapValuationSubringInclusion (L := L) O) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨h0, hi⟩ := ne_zero_and_inv_mem_of_isUnit O _ hx
  have h0' : (x : L) ≠ 0 := fun h => h0 (by simp [ComapValuationSubringInclusion, h])
  refine isUnit_of_inv_mem_valuationSubring _ x h0' ?_
  rw [ValuationSubring.mem_comap, map_inv₀]
  exact hi

end V
end PadicSections
