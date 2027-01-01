import GaussianModel.FormsAsCovers.MainTheorem.Robustness.SubquotientMaps
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.ExcessVolume
import GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.AmpleDegreeAxes

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open Grand.Limit Transport Tests.Filtration
variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h g : Deg H}

theorem exists_height (am : IsAmple (Y.all.rich H) h) (pos : 0 < X.vol h) :
    ∃ f : Deg H → ℝ, (∀ D, 0 ≤ f D) ∧ (∀ t ≥ (0 : ℝ), f (t • h) = t) ∧ ∀ a b : Deg H, ∀ s ∈ Y.all.sec ↑(b - a), s ≠ 0 → f a ≤ f b := by
  let S (D : Deg H) : Set ℝ := insert 0 {t | ∃ U : P → ℝ, IsConvex U ∧ U + t • h.1 ≤ D.1}
  have bound {D : Deg H} {K : ℝ} (z : 0 ≤ K) (c : IsConvex (K • h - D).1) : K ∈ upperBounds (S D) := by
    rintro t (rfl | ⟨U, u, l⟩); exact z
    by_contra! lt
    have p := sub_pos.2 lt
    have := Summit.Model.Effective.vol_le (X := X) (A := (t - K) • h.1) (B := (0 : ℝ) • h.1) ((Summit.Model.Effective.of_convex (u.add c)).mono fun x => by
      have := l x; simp at this ⊢; linarith) (Divisors.smul_mem p.le am.nef) (Divisors.smul_mem le_rfl am.nef)
    rw [X.vol_smul (U := h.1) am.nef p.le, X.vol_smul (U := h.1) am.nef le_rfl, zero_pow (NeZero.ne d), zero_mul] at this
    exact this.not_gt (by positivity)
  have bdd (D) : BddAbove (S D) := let ⟨K, z, l⟩ := ((Filter.eventually_ge_atTop 0).and (am.eventually D)).exists; ⟨K, bound z l.2⟩
  refine ⟨fun D => sSup (S D), fun D => le_csSup (bdd D) (.inl rfl), fun t z => IsGreatest.csSup_eq ⟨.inr ⟨0, Divisors.unit_mem (zero_mem _), by simp⟩,
    bound z (by rw [sub_self]; exact Divisors.unit_mem (zero_mem _))⟩, fun a b s m z => csSup_le_csSup (bdd b) ⟨0, .inl rfl⟩ (Set.insert_subset_insert ?_)⟩
  obtain ⟨V, Q, near, l, -⟩ := Or.resolve_left m z
  exact fun t ⟨U, u, k⟩ => ⟨U + V, u.add near.1, fun x => by have := l x; have := k x; simp at *; linarith⟩

end FormsAsCovers.Summit.Robustness
