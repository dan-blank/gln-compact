import Mathlib
import AnabelianGeometry.Foundations.Curves.FunctionsOfBoundedDegree.DegreeZeroDivisors

noncomputable section

namespace PadicSections
namespace G
namespace PlacePullbackByAutomorphism

open B

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem const_of (hL0 : Module.finrank k (LSp (0 : HDiv k L)) = 1) (h : L)
    (hh : ∀ V : HPlace k L, V.1.valuation h ≤ 1) : ∃ c : k, h = algebraMap k L c := by
  have hin : ∀ x : L, (∀ V : HPlace k L, V.1.valuation x ≤ 1) → x ∈ LSp (0 : HDiv k L) := by
    intro x hx
    refine Submodule.subset_span ?_
    intro V t _
    simpa using hx V
  have h1 : (1 : L) ∈ LSp (0 : HDiv k L) := hin 1 fun V => by simp
  have hne : (⟨1, h1⟩ : LSp (0 : HDiv k L)) ≠ 0 := fun e => one_ne_zero (congrArg Subtype.val e)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hL0 ⟨h, hin h hh⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.algebraMap_eq_smul_one]

theorem fix_top (a : L ≃ₐ[k] L) (f : L) (hf : a f = f) (hgen : IntermediateField.adjoin k {f} = ⊤) :
    a = 1 := by
  have hle : IntermediateField.adjoin k {f} ≤ IntermediateField.fixedField (Subgroup.zpowers a) := by
    rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
    intro x hx
    have hs : Subgroup.zpowers a ≤ MulAction.stabilizer (L ≃ₐ[k] L) f :=
      Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 hf)
    exact MulAction.mem_stabilizer_iff.1 (hs hx)
  ext x
  have hx : x ∈ IntermediateField.adjoin k {f} := by rw [hgen]; trivial
  exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hx) a (Subgroup.mem_zpowers a)

end PlacePullbackByAutomorphism
end G
end PadicSections
