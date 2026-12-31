import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PlaceValues

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U O : Subgroup Y.Q} {k s : MulAut Y.Q}
theorem multiplier_Hm_mul {u v} (a : HasMultiplier₂ k u) (b : HasMultiplier₂ s v) : HasMultiplier₂ (k * s) (u * v) := ⟨a.1.comp b.1, fun l m c d =>
  (b.2 (l.comp k.toMonoidHom) (m.comp k.toMonoidHom) (c.comp a.1) (d.comp a.1)).trans ((congrArg _ (a.2 l m c d)).trans (by simp [mul_assoc, mul_left_comm]))⟩
theorem hasMultiplier_conj_one (y : Y.Q) : HasMultiplier₂ (conj y) 1 := ⟨show Continuous fun z => y * z * y⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩
theorem hasMultiplier_pow {u} (a : HasMultiplier₂ k u) (n : ℕ) : HasMultiplier₂ (k ^ n) (u ^ n) := n.rec (by simpa using hasMultiplier_conj_one (1 : Y.Q)) fun n q => by rw [pow_succ, pow_succ]; exact multiplier_Hm_mul q a
theorem exists_monoidHom_eq_form {A : Type} [AddCommGroup A] [TopologicalSpace A] {l : Y.Q → A} (h : IsZeroExtendedHom U l) : ∃ f : U →* Multiplicative A, ∀ y : U, l y = (f y).toAdd := ⟨.mk' (fun y => .ofAdd (l y)) fun a b => h.2.2 _ a.2 _ b.2, fun _ => rfl⟩
theorem form_comp_conj {A : Type} [AddCommGroup A] [TopologicalSpace A] {l : Y.Q → A} (h : IsZeroExtendedHom U l) {y} (m : y ∈ U) : l ∘ conj y = l := _root_.funext fun z => (em (z ∈ U)).elim
  (fun o => (exists_monoidHom_eq_form h).elim fun f e => (e ((⟨y, m⟩ : U) * (⟨z, o⟩ : U) * (⟨y, m⟩ : U)⁻¹)).trans (by rw [map_mul f, map_mul f, map_inv f, mul_inv_cancel_comm]; exact (e ⟨z, o⟩).symm)) fun o => (h.2.1 _ (mt (U.le_normalizer m z).2 o)).trans (h.2.1 z o).symm
theorem Ho_indicator_and_eq_zero_of_restrict {m : Y.Q → ℂ_[p]} (h : IsZeroExtendedHom U m) (o : IsOpen (O : Set Y.Q)) (le : O ≤ U) : IsZeroExtendedHom O (Set.indicator O m) ∧ ((∀ y ∈ O, m y = 0) → m = 0) := by
  refine ⟨⟨h.1.indicator (by simp [IsClopen.frontier_eq ⟨O.isClosed_of_isOpen o, o⟩]) , fun y => (Set.indicator_of_notMem · m), fun y a z b => by
    rw [Set.indicator_of_mem a, Set.indicator_of_mem b, Set.indicator_of_mem (O.mul_mem a b), h.2.2 y (le a) z (le b)]⟩, fun w => _root_.funext fun y => (em (y ∈ U)).elim (fun a => ?_) (h.2.1 y)⟩
  have := O.quotient_finite_of_isOpen o
  obtain ⟨n, n0, -, q⟩ := O.exists_pow_mem_of_index_ne_zero O.index_ne_zero_of_finite y
  obtain ⟨f, e⟩ := exists_monoidHom_eq_form h
  have := (e (⟨y, a⟩ ^ n)).symm.trans (w _ q)
  rw [map_pow, toAdd_pow, ← e] at this
  simpa [n0.ne'] using this
end ProPGrothendieck.SO.C
