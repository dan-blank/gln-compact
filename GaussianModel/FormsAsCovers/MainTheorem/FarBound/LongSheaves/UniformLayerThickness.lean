import GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MatrixSectionDefects
import GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.BoundedLayers

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Finset Transport Transport.Frame
open Grand.Limit (Divisors IsConvex)
open scoped Grand.GradedComplexes

variable {P : Type} [Divisors P] {d k : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h : Deg H} {E : Y.Cx H} {σ : Stability (Y.Cx H)} {C θ : ℝ}

theorem sum_gauge_le {z y β I Q} (f : IsSharp (Y.all.rich H) h C z σ) (i : AreImages σ E y k β I Q) (last : IsZero (I k)) (k0 : 0 < k) (pos : 0 < θ) (small : C * θ ≤ 1 / 24) :
    ∑ j ∈ range k, gauge h (θ / k) (Q j) ≤ (2 * sumCost d C + 2 * C ^ 2) * gauge h θ E := by
  have C1 := f.one_le
  let U : Submonoid (Y.all.Alg H) := ⟨⟨injective Y H, mul_mem_injective⟩, 0, 1, Y.all.one le_rfl, isUnit_one, Tests.Filtration.of_one⟩
  obtain ⟨s₀, m₀⟩ : ∃ s, s ∈ injective Y H ∧ s ∈ Y.all.deg H ((θ / k) • h) := by
    obtain ⟨x, m, u⟩ := Y.exists_central ((Y.all.rich H).nef.smul_mem (r := θ / k) (by positivity) f.ample.nef)
    exact ⟨_, ⟨(θ / k) • h, x, m, u, rfl⟩, Tests.Filtration.of_mem ..⟩
  have best j : ∃ s, (s ∈ U ∧ s ∈ Y.all.deg H ((θ / k) • h)) ∧ thinAt h (θ / k) (Q j) ≤ 2 * loss h ((θ / k) • h) s (Q j) := by
    by_contra! n
    have : thinAt h (θ / k) (Q j) ≤ thinAt h (θ / k) (Q j) / 2 := thin_le_of (div_nonneg (thin_nonneg ..) zero_le_two) fun s a b => by linarith [n s ⟨a, b⟩]
    linarith [n s₀ m₀, loss_nonneg h ((θ / k) • h) s₀ (Q j)]
  choose s m l using best
  have sum := sum_loss_le f (moves Y H) i last U m k0 pos small (.refl ((Y.all.rich H).nef.smul_mem (by positivity) f.ample.nef))
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ (by positivity)] at sum
  have mass := i.sum_mass le_rfl
  grw [(σ.proj_additive 0).zero last, sub_zero, le_of_abs_le (Rate.Fast.abs_proj σ 0 E), f.mass_le] at mass
  calc _ ≤ ∑ j ∈ range k, (2 * loss h ((θ / k) • h) (s j) (Q j) + θ * (C * σ.mass (Q j))) := sum_le_sum fun j _ =>
        add_le_add (l j) (mul_le_mul (div_le_self pos.le (mod_cast k0)) (f.le_mass _) (size_nonneg ..) pos.le)
    _ ≤ 2 * (sumCost d C * gauge h θ E) + θ * (C * (2 * (C * size h E))) := by simp only [sum_add_distrib, ← mul_sum]; grw [sum, mass]; rfl
    _ ≤ _ := by unfold Transport.gauge; linarith [mul_nonneg (sq_nonneg C) (show 0 ≤ thinAt h θ E from thin_nonneg ..)]

end FormsAsCovers.Summit.Far.Long
