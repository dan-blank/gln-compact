import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
theorem conj_action_intertwines_and_adjoin_eq_top {R Γ G H H' : Type} [Field R] [Group Γ] [Group G] [AddCommGroup H] [Module R H] [AddCommGroup H'] [Module R H'] (φ : H ≃ₗ[R] H') (η : Γ →* Module.End R H) (f : G →* Γ) :
    ∃ η' : Γ →* Module.End R H', (∀ a l, φ.symm (η' a l) = η a (φ.symm l)) ∧ (∀ a l, η' a (φ l) = φ (η a l)) ∧ (Algebra.adjoin R (Set.range (η'.comp f)) = ⊤ → Algebra.adjoin R (Set.range η) = ⊤) := by
  let A := φ.conjAlgEquiv R
  refine ⟨(A : Module.End R H →* Module.End R H').comp η, fun _ _ => φ.symm_apply_apply _, fun a l => congrArg (fun t => φ (η a t)) (φ.symm_apply_apply l), fun a => eq_top_iff.2 fun t _ => ?_⟩
  have : Algebra.adjoin R (Set.range (((A : Module.End R H →* Module.End R H').comp η).comp f)) ≤ (Algebra.adjoin R (Set.range η)).map (A : Module.End R H →ₐ[R] Module.End R H') :=
    Algebra.adjoin_le (by rintro _ ⟨γ, rfl⟩; exact ⟨η (f γ), Algebra.subset_adjoin ⟨_, rfl⟩, rfl⟩)
  obtain ⟨t', i, j⟩ := this (a ▸ Algebra.mem_top : A t ∈ _)
  exact A.injective j ▸ i
theorem exists_linearEquiv_of_injective_range_eq {R H V : Type} [Field R] [AddCommGroup H] [Module R H] [AddCommGroup V] [Module R V] {Φ : H →ₗ[R] V} (inj : Function.Injective Φ) {W : Submodule R V} (rg : Φ.range = W) :
    ∃ φ : H ≃ₗ[R] W, ∀ l, (φ l).1 = Φ l := ⟨(LinearEquiv.ofInjective Φ inj).trans (LinearEquiv.ofEq _ _ rg), fun _ => rfl⟩
end ProPGrothendieck.AbsoluteGenusZero
