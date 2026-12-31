import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.OpenImage.GroupsAndFields
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.SolutionSubfieldToCurve

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField CurvesBelowTowersStatements
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {K Ω Q : Type} [Field K] [Field Ω] [Algebra K Ω]

def galoisInclusionHom₂ {L M : IntermediateField K Ω} (hM : M ≤ L) : (Ω ≃ₐ[L] Ω) →* (Ω ≃ₐ[M] Ω) :=
  MonoidHom.mk' (algEquivOverSubfieldOfLe hM) fun _ _ => rfl

theorem exists_mul_inv_inclusion_mem_geometricGroup {L M : IntermediateField K Ω} (hM : M ≤ L)
    (hs : ∀ σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω, ∃ s : Ω ≃ₐ[L] Ω, ∀ c : algebraicClosure K Ω, s (c : Ω) = (σ c : Ω))
    (u : Ω ≃ₐ[M] Ω) : ∃ s, u * (galoisInclusionHom₂ hM s)⁻¹ ∈ Ge M := by
  obtain ⟨s, hs⟩ := hs ((u.symm.restrictScalars K).algebraicClosure)
  refine ⟨s⁻¹, (mem_geometricGroup_iff_fixes_isAlgebraic _).2 fun y hy => ?_⟩
  have : s y = u.symm y := hs ⟨y, mem_algebraicClosure_iff.2 hy⟩
  show u (s y) = y
  rw [this, u.apply_symm_apply]

variable [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] [Group Q] [TopologicalSpace Q]

theorem surjective_of_represents_tower {M : IntermediateField K Ω} (T : BranchedGaloisCover (algebraicClosure K Ω) Q) (e : T.KK →ₐ[algebraicClosure K Ω] Ω) (hc : Cv M ∅)
    (he : (fx (algebraicClosure K Ω) T.af ⊤).map e = GeometricFunctionField M) {i : Ge M →* Q} (hr : Rep M i T e) : Function.Surjective i := fun d => by
  let _ : Algebra T.KK Ω := e.toRingHom.toAlgebra
  have : Algebra.IsIntegral T.KK Ω := ⟨isIntegral_tower_embedding T e hc he⟩
  have : IsAlgClosure T.KK Ω := ⟨inferInstance, inferInstance⟩
  let γ := IsAlgClosure.equivOfEquiv Ω Ω (T.af d)
  have h1 : ∀ z, γ (e z) = e (T.af d z) := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω (T.af d)
  have h2 : ∀ y ∈ GeometricFunctionField M, γ y = y := fun y hy => by
    rw [← he] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    exact (h1 z).trans (congrArg e ((tower_mem_fixedField_top_iff _ _).1 hz d))
  let s : Ω ≃ₐ[M] Ω := { γ with commutes' := fun m => h2 _ (subset_adjoin _ _ m.2) }
  have hs : s ∈ Ge M := (mem_geometricGroup_iff_fixes_isAlgebraic s).2 fun y hy => h2 y ((GeometricFunctionField M).algebraMap_mem ⟨y, mem_algebraicClosure_iff.2 hy⟩)
  exact ⟨⟨s, hs⟩, deck_eq_of_embedded_action_eq T e fun z => (hr.2 _ z).trans (h1 z)⟩

end ProPGrothendieck
