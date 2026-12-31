import GaussianModel.FormsAsCovers.NearClass.Archimedean.ClosedForms
import GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.CoarsePolarisation

namespace FormsAsCovers.Near.Arch

open Filter Infinity.Norm
open Grand.Limit (Divisors DominatedSizeLE SizeLE IsConvex IsOperation)
open Infinity.Polar (large domLE_max domLE_min eventually_series summable_squares)

variable {P : Type} [Divisors P] {z W D f g : P → ℝ} {M : ℝ}

theorem domLE_sq (n : 0 ≤ z) (one : 1 ≤ M) (dz : DominatedSizeLE z M) (le : ∀ p, |f p| ≤ M) (d : DominatedSizeLE (z * f) M) : DominatedSizeLE (z * f ^ 2) (12 * M ^ 3) := by
  refine (IsOperation.dominatedSizeLE_sum (M := 2 * M ^ 2) (u := ![z * f, z]) (N := fun _ => M) (fun p => ⟨![2 * f p, -f p ^ 2], Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    by simp; ring, fun q => ?_⟩) (by positivity) (Fin.forall_fin_two.2 ⟨d, dz⟩)).mono (by simp; linarith)
  · simp; nlinarith [le p]
  · simp only [Matrix.cons_val, abs_neg, abs_pow]; grw [le]; nlinarith
  · simp; linarith [mul_nonneg (show 0 ≤ z q from n q) (sq_nonneg (f p - f q))]

theorem domLE_mul (n : 0 ≤ z) (one : 1 ≤ M) (dz : DominatedSizeLE z M) (lf : ∀ p, |f p| ≤ M) (lg : ∀ p, |g p| ≤ M) (df : DominatedSizeLE (z * f) M) (dg : DominatedSizeLE (z * g) M) :
    DominatedSizeLE (z * f * g) (48 * M ^ 3) :=
  have sq {h} := domLE_sq (f := h) (M := M + M) n (by linarith) (dz.mono (by linarith))
  ((((sq (h := f + g) (fun p => (abs_add_le ..).trans (add_le_add (lf p) (lg p))) ((df.add dg).congr fun _ => (mul_add ..).symm)).sub
    (sq (h := f - g) (fun p => (abs_sub ..).trans (add_le_add (lf p) (lg p))) ((df.sub dg).congr fun _ => (mul_sub ..).symm))).const_mul 4⁻¹).congr
      fun p => by dsimp; ring).mono (by rw [abs_of_pos (by positivity)]; linarith)

theorem eventually_dominates {X : Type} {u : X → P → ℝ} {R S : X → ℝ} (pos : ∀ a, 0 < R a) (sum : Summable S) (h : ∀ a, DominatedSizeLE (u a) (R a * S a)) :
    ∀ᶠ H in large P, ∀ {Y : Tests.Space P} (F : Setup Y), (∀ u, u ∈ Y.Convex ↔ IsConvex u) → F.H = H → ∀ a, F.Dom (R a) (u a) := by
  choose J size dom using fun a => (((h a).const_mul (R a)⁻¹).mono (M' := S a) (by simp [abs_of_pos (pos a), (pos a).ne'])).2
  filter_upwards [eventually_series (fun a => (dom a).convex) size sum] with H x Y F hY e a
  have : F.Dom 1 ((R a)⁻¹ • u a) := by rw [Fibre.Dom, one_smul, e]; exact ⟨(hY _).2 ((dom a).mono (x a)).1, (hY _).2 ((dom a).mono (x a)).2⟩
  simpa [abs_of_pos (pos a), (pos a).ne'] using this.smul (R a)

end FormsAsCovers.Near.Arch
