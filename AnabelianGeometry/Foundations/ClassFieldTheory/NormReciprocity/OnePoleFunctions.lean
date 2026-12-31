import AnabelianGeometry.Foundations.ClassFieldTheory.NormReciprocity.InverseCongruence
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.IdeleRepresentative
import AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.DegreeBound

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

section
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem principal_divisor_eq_zero_of_nonpos (hb : FunctionFieldBasicProperties ka K) (a : K) (ha : a ≠ 0) (D : B.HDiv ka K) (hD : B.IsDivOf ka K a D)
    (h : ∀ x, D x ≤ 0) : D = 0 := by
  have hdeg : D.deg = 0 := hb.2.2.2.2.2.1 a D ha hD
  unfold B.HDiv.deg Finsupp.sum at hdeg
  have hle : ∀ x ∈ D.support, D x * (x.deg : ℤ) ≤ 0 := fun x _ =>
    mul_nonpos_of_nonpos_of_nonneg (h x) (Int.natCast_nonneg _)
  have h0 := (Finset.sum_eq_zero_iff_of_nonpos hle).1 hdeg
  ext x
  rw [Finsupp.zero_apply]
  by_contra hx
  have hm : x ∈ D.support := Finsupp.mem_support_iff.2 hx
  have hd := (hb.2.2.2.2.2.2.1 x).1
  have := h0 x hm
  rcases mul_eq_zero.1 this with h1 | h1
  · exact hx h1
  · omega

theorem principal_divisor_eq_zero_of_nonneg (hb : FunctionFieldBasicProperties ka K) (a : K) (ha : a ≠ 0) (D : B.HDiv ka K) (hD : B.IsDivOf ka K a D)
    (h : ∀ x, 0 ≤ D x) : D = 0 := by
  have hD' : B.IsDivOf ka K a⁻¹ (-D) := by
    intro V t ht
    rw [map_inv₀, hD V t ht, Finsupp.neg_apply, zpow_neg]
  have := principal_divisor_eq_zero_of_nonpos hb a⁻¹ (inv_ne_zero ha) (-D) hD' (fun x => by
    rw [Finsupp.neg_apply]; have := h x; omega)
  exact neg_eq_zero.1 this

end

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
