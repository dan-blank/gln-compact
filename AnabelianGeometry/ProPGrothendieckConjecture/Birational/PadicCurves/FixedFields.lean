import AnabelianGeometry.ProPGrothendieckConjecture.Birational.FieldTowers
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TowerDefs
import AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.GenericPoint
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.GaloisTowers.Basic
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.AlgebraicNumbersDense

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField Polynomial

theorem isGalois_fixedField_map_of_normal {F Ω Γ : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω] [Group Γ] (r : Γ →* Ω ≃ₐ[F] Ω) (B : Subgroup Γ)
    (h : fixedField r.range = ⊥) : (B.index ≠ 0 → FiniteDimensional F (fixedField (B.map r))) ∧ (B.Normal → IsGalois F (fixedField (B.map r))) := by
  have d : DenseRange r := by
    have e := InfiniteGalois.fixingSubgroup_fixedField ⟨r.range.topologicalClosure, r.range.isClosed_topologicalClosure⟩
    have e' : fixedField r.range.topologicalClosure = ⊥ := eq_bot_iff.2 fun z hz => h ▸ fun g => hz ⟨g.1, r.range.le_topologicalClosure g.2⟩
    simp only [e', fixingSubgroup_bot] at e
    intro g
    have : g ∈ r.range.topologicalClosure := e ▸ Subgroup.mem_top g
    exact this
  refine ⟨fun i => ?_, fun nm => ?_⟩
  · have : Finite (Γ ⧸ B) := Subgroup.index_ne_zero_iff_finite.1 i
    set H := (fixedField (B.map r)).fixingSubgroup
    have c : IsClosed (H : Set (Ω ≃ₐ[F] Ω)) := InfiniteGalois.fixingSubgroup_isClosed _
    have : Finite ((Ω ≃ₐ[F] Ω) ⧸ H) := by
      refine .of_surjective (fun c : Γ ⧸ B => (r c.out : _ ⧸ H)) fun q => ?_
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have : g ∈ ⋃ c : Γ ⧸ B, (fun g => (r c.out)⁻¹ * g) ⁻¹' (H : Set _) := by
        refine d.induction_on g (isClosed_iUnion_of_finite fun _ => c.preimage (continuous_const_mul _)) fun a => Set.mem_iUnion.2 ⟨a, ?_⟩
        refine (le_iff_le _ _).1 le_rfl ⟨_, QuotientGroup.eq.1 (QuotientGroup.out_eq' (a : Γ ⧸ B)), by simp⟩
      obtain ⟨c, hc⟩ := Set.mem_iUnion.1 this
      exact ⟨c, QuotientGroup.eq.2 hc⟩
    have := Subgroup.finiteIndex_of_finite_quotient (H := H)
    exact (InfiniteGalois.isOpen_iff_finite _).1 (H.isOpen_of_isClosed_of_finiteIndex c)
  · have : Normal F (fixedField (B.map r)) := by
      refine normal_iff_forall_map_le'.2 ?_
      rintro σ _ ⟨x, hx, rfl⟩ ⟨_, b, hb, rfl⟩
      obtain ⟨a, ha⟩ := d.exists_mem_open ((stabilizer_isOpen_of_isIntegral (K := F) x).preimage (continuous_const_mul σ⁻¹)) ⟨σ, by simp⟩
      have e : σ x = r a x := by
        have : σ.symm (r a x) = x := ha
        exact (σ.symm_apply_eq.1 this).symm
      have := hx ⟨_, _, nm.conj_mem' b hb a, rfl⟩
      show r b (σ x) = σ x
      rw [e]
      simpa [Subgroup.smul_def, AlgEquiv.symm_apply_eq] using this
    exact {}

variable {p : ℕ} [Fact p.Prime]
theorem gt_of_surjective {n : ℕ} {L M : Type} [Field L] [Field M] (φ : L →+* M) (s : Function.Surjective φ) (h : HyperbolicCurves.IsGaloisTowerOverSubPadic p n L) : HyperbolicCurves.IsGaloisTowerOverSubPadic p n M := by
  let := φ.toAlgebra
  have : Module.Finite L M := .of_surjective (Algebra.linearMap L M) s
  exact HyperbolicCurves.gt_of_fg_extension n L M h (fg_top _ _)

variable {k : Type} [Field k] [Algebra ℚ_[p] k] [IsAlgClosure ℚ_[p] k]
end ProPGrothendieck.Birational₂
