import AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
variable {K Ω Q : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω)

theorem mem_geometricGroup_iff_fixes_algebraic (s : Ω ≃ₐ[L] Ω) : s ∈ Ge L ↔ ∀ x, IsAlgebraic K x → s x = x := by
  rw [Ge, mem_fixingSubgroup_iff]; rfl

theorem geometricGroup_normal : (Ge L).Normal := ⟨fun x hx s => by
  rw [mem_geometricGroup_iff_fixes_algebraic] at hx ⊢
  intro y hy
  have : IsAlgebraic K (s⁻¹ y) := hy.algHom ((s⁻¹).restrictScalars K : Ω →ₐ[K] Ω)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hx _ this, ← AlgEquiv.mul_apply, mul_inv_cancel]; rfl⟩

theorem isGalois_of_isAlgClosed_of_isAlgebraic₂ [CharZero K] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] : IsGalois L Ω := by
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  have : CharZero L := algebraRat.charZero _
  infer_instance

theorem isClosed_geometricGroup [Algebra.IsAlgebraic L Ω] : IsClosed (Ge L : Set (Ω ≃ₐ[L] Ω)) := by
  have : (Ge L : Set (Ω ≃ₐ[L] Ω)) = ⋂ x ∈ {x : Ω | IsAlgebraic K x}, (MulAction.stabilizer (Ω ≃ₐ[L] Ω) x : Set _) := by
    ext s
    simp only [SetLike.mem_coe, mem_geometricGroup_iff_fixes_algebraic, Set.mem_iInter, Set.mem_ofPred_eq, MulAction.mem_stabilizer_iff]
    rfl
  rw [this]
  exact isClosed_biInter fun x _ => Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral x)

end FinitelyGeneratedFields
end ProPGrothendieck
