import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.FreeSheafThinness

noncomputable section

namespace FormsAsCovers.Summit.Far.Tame

open CategoryTheory RamanujanBound GenericFibreTheory.Rational Filter Finset Transport Transport.Frame Robustness.Ranks
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {h : Deg H} {F : Y'.Cx H} {Q E : Y.Cx H} {c N Λ θ : ℝ}

theorem Under.linear (u : Under h c F Q) (am : IsAmple (Y.all.rich H) h) (c0 : 0 ≤ c) (b : Below (Y.all.rich H) h N 1 Q E)
    (l : Transport.size h E ≤ Λ ∧ ∀ θ ∈ Set.Icc 0 1, thinAt h θ E ≤ θ * Λ) (m : θ ∈ Set.Ioc 0 1) : thinAt h θ F ≤ (6 + 2 * cost d 1) * (c * N) * Λ * θ := by
  have := b.nonneg; have := (size_nonneg ..).trans l.1; have p := m.1; have := cost_twist_constant_pos d 1
  have s : Transport.size h Q ≤ N * Λ := by grw [← l.1, ← b.size, one_mul]
  obtain le | lt := le_or_gt (2 * θ) 1
  · have dom := Dom.refl (am.smul (mul_pos two_pos p)).nef
    have t : thinAt h (2 * θ) Q ≤ N * (2 * θ * Λ + 2 * θ * Λ) := thin_le_of (by positivity) fun s i j =>
      ((one_mul _).ge.trans (b.loss s (by positivity) le dom)).trans (by grw [loss_le_thin i j, ← thinAt, l.2 _ ⟨by positivity, le⟩, l.1])
    grw [thinAt, u.thin (v := θ • h) (g := (2 * θ) • h) ⟨by positivity, le⟩ (am.smul p).nef (by convert am.smul p using 1; module) dom, ← thinAt, t, s, ← sub_nonneg]
    ring_nf; positivity
  grw [thinAt, thin_le_size (A := Y'.all.rich H) (K := 1) am.nef (.of_abs am.nef ((abs_of_pos p).trans_le m.2)), u.size, s, ← show 1 / 2 ≤ θ by linarith, ← sub_nonneg]
  ring_nf; positivity

end FormsAsCovers.Summit.Far.Tame
