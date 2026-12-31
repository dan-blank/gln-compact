import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.CharacterEigenspace

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
theorem mulAut_inv_mem_of_finiteIndex {P : Type} [Group P] (O : Subgroup P) [O.FiniteIndex] (a : MulAut P) (u : ∀ x ∈ O, a x ∈ O) {y} (m : y ∈ O) : a⁻¹ y ∈ O := by
  have l : O.map a.toMonoidHom ≤ O := Subgroup.map_le_iff_le_comap.2 u
  have i : (O.map a.toMonoidHom).index = O.index := O.index_map_equiv a
  have e := Subgroup.relIndex_mul_index l
  rw [i, mul_eq_right₀ Subgroup.FiniteIndex.index_ne_zero, Subgroup.relIndex_eq_one] at e
  obtain ⟨x, n, rfl⟩ := e m
  simpa using n
theorem exists_geometric_restriction_of_le {k F : Type} [Field k] [Field F] [Algebra k F] {M Y : IntermediateField k F} (l : M ≤ Y) (s : Ge Y) : ∃ s' : Ge M, ∀ z, s.1 z = s'.1 z :=
  ⟨⟨{ s.1.toRingEquiv with commutes' := fun x => s.1.commutes ⟨x.1, l x.2⟩ }, (_root_.mem_fixingSubgroup_iff _).2 fun y m => (_root_.mem_fixingSubgroup_iff _).1 s.2 y m⟩, fun _ => rfl⟩
theorem exists_linearEquiv_curveHomProduct {p : ℕ} [Fact p.Prime] {k F N : Type} [Field k] [Field F] [Algebra k F] [Group N] [TopologicalSpace N] (Y : IntermediateField k F) (T : Set N) (f : Ge Y → N)
    (b : Set.BijOn (· ∘ f) (PadicComplexHoms p T) (PadicComplexHoms p (MaxProPUnramifiedKernel Y ∅ p : Set (Ge Y)))) : ∃ Ψ : continuousAdditiveSubmodule p T ≃ₗ[ℂ_[p]] CurveHomProduct p fun _ : Fin 1 => Y, ∀ l s, (l 0).1 s = (Ψ.symm l).1 (f s) := by
  let g : continuousAdditiveSubmodule p T →ₗ[ℂ_[p]] CurveHomProduct p fun _ : Fin 1 => Y :=
    { toFun := fun l _ => ⟨l.1 ∘ f, (mem_span_padicComplexHoms_iff p _).2 (b.1 l.2)⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have i : Function.Bijective g := ⟨fun l l' e => Subtype.ext (b.2.1 l.2 l'.2 (congrArg (fun v => (v 0).1) e)), fun v => by
    obtain ⟨l, m, e⟩ := b.2.2 ((mem_span_padicComplexHoms_iff p _).1 (v 0).2)
    exact ⟨⟨l, m⟩, funext fun j => by obtain rfl := Subsingleton.elim j 0; exact Subtype.ext e⟩⟩
  refine ⟨LinearEquiv.ofBijective g i, fun l s => ?_⟩
  obtain ⟨l, rfl⟩ := (LinearEquiv.ofBijective g i).surjective l
  rw [LinearEquiv.symm_apply_apply]
  rfl
end ProPGrothendieck.AbsoluteGenusZero
