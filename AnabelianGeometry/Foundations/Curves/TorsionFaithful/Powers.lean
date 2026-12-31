import Mathlib
import AnabelianGeometry.Foundations.Curves.TorsionFaithful.ReductionToPrimeOrder

namespace PadicSections
namespace G

open PadicSections.B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem place_push_comp₃ (s t u : ConstantPreservingAut₃ k F) (h : ∀ y, u.σ y = s.σ (t.σ y))
    (V : HPlace k F) : HPlace.push u V = HPlace.push s (HPlace.push t V) := by
  have e : ∀ x, u.σ.symm x = t.σ.symm (s.σ.symm x) := by
    intro x
    rw [RingEquiv.symm_apply_eq, h]
    simp
  apply Subtype.ext
  ext x
  simp only [HPlace.push, ValuationSubring.mem_comap]
  change u.σ.symm x ∈ V.1 ↔ t.σ.symm (s.σ.symm x) ∈ V.1
  rw [e]

theorem place_push_id (u : ConstantPreservingAut₃ k F) (h : ∀ y, u.σ y = y) (V : HPlace k F) :
    HPlace.push u V = V := by
  have e : ∀ x, u.σ.symm x = x := by
    intro x
    rw [RingEquiv.symm_apply_eq, h]
  apply Subtype.ext
  ext x
  simp only [HPlace.push, ValuationSubring.mem_comap]
  change u.σ.symm x ∈ V.1 ↔ x ∈ V.1
  rw [e]

theorem divisor_push_comp (s t u : ConstantPreservingAut₃ k F) (h : ∀ y, u.σ y = s.σ (t.σ y)) (D : HDiv k F) :
    HDiv.push u D = HDiv.push s (HDiv.push t D) := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext V
  exact place_push_comp₃ s t u h V

theorem divisor_push_id (u : ConstantPreservingAut₃ k F) (h : ∀ y, u.σ y = y) (D : HDiv k F) :
    HDiv.push u D = D := by
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  have : (HPlace.push u : HPlace k F → HPlace k F) = id := funext (place_push_id u h)
  rw [this, Finsupp.mapDomain_id]

end

end G
end PadicSections
