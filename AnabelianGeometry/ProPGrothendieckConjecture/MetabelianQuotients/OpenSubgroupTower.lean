import AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)

theorem exists_algHom_factor_of_mem_fieldRange {k M M' K : Type} [Field k] [Field M] [Field M'] [Field K] [Algebra k M] [Algebra k M'] [Algebra k K]
    (j : M →ₐ[k] K) (φ : M' →ₐ[k] K) (h : ∀ m, φ m ∈ j.fieldRange) : ∃ f : M' →ₐ[k] M, ∀ m, j (f m) = φ m := by
  let u := AlgEquiv.ofInjectiveField j
  exact ⟨u.symm.toAlgHom.comp (φ.codRestrict j.range h), fun m => congrArg Subtype.val (u.apply_symm_apply ⟨φ m, h m⟩)⟩

end ProPGrothendieck.MetabelianQuotients
