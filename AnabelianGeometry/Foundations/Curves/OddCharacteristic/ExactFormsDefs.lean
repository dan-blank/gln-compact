import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

variable (k F) in
def WGa (n : ℕ) : AddSubgroup (HDiv k F × HDiv k F) where
  carrier := {x | x.2 ∈ DegreeZeroDivisors k F ∧ x.1 + (n : ℤ) • x.2 ∈ Prin k F}
  zero_mem' := ⟨(DegreeZeroDivisors k F).zero_mem, by simpa using (Prin k F).zero_mem⟩
  add_mem' := by
    rintro ⟨E₁, D₁⟩ ⟨E₂, D₂⟩ ⟨h₁, p₁⟩ ⟨h₂, p₂⟩
    refine ⟨(DegreeZeroDivisors k F).add_mem h₁ h₂, ?_⟩
    have := (Prin k F).add_mem p₁ p₂
    simp only [Prod.fst_add, Prod.snd_add, smul_add]
    convert this using 1
    abel
  neg_mem' := by
    rintro ⟨E, D⟩ ⟨h, hp⟩
    refine ⟨(DegreeZeroDivisors k F).neg_mem h, ?_⟩
    have := (Prin k F).neg_mem hp
    simp only [Prod.fst_neg, Prod.snd_neg, smul_neg]
    convert this using 1
    abel

end G
end PadicSections

end
