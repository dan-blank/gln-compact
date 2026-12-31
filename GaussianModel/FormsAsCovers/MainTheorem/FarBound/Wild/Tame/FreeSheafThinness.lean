import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.QuotientLengths
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.FineSheafApproximation

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Tame

open CategoryTheory Limits RamanujanBound GenericFibreTheory.Rational Finset Transport Transport.Frame Robustness.Ranks Robustness.Hodge
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open FormsAsCovers.Language.Thick (coh)

variable {P : Type} [Divisors P] {d k : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {u : Deg H} {r : ℝ}

theorem add_pow_le_linear {x y θ : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (m : θ ∈ Set.Icc 0 1) (d : ℕ) : (x + θ * y) ^ d - x ^ d ≤ θ * (x + y) ^ d := by
  have := (convexOn_pow d).2 p (add_nonneg p q) (sub_nonneg.2 m.2) m.1 (sub_add_cancel ..)
  rw [show (1 - θ) • x + θ • (x + y) = x + θ * y by simp; ring] at this
  simp only [smul_eq_mul] at this; linarith [mul_nonneg m.1 (pow_nonneg p d)]

set_option maxHeartbeats 400000 in
theorem free_le (𝕋 : Summit.Near.EvenSiteBaseChange Y) (pos : 0 < r) (big : X.IsBig u) (one : 1 ≤ k) :
    letI F := (tw _ _ u).obj (Free.sheaf 𝕋.base pos H).cx; letI Λ := (d + 1) * (r * X.vol u * ((d + 2) * k) ^ d)
    size (k • u) F ≤ Λ ∧ ∀ θ ∈ Set.Icc 0 1, thinAt (k • u) θ F ≤ θ * Λ := by
  obtain ⟨(j : free 𝕋 u pos ⟶ _), iso⟩ := exists_toCoh (Free.sheaf 𝕋.base pos H) (hasRows 𝕋 pos) u
  generalize (tw _ _ u).obj (Free.sheaf 𝕋.base pos H).cx = F at *
  have row {a} (x : ℝ) (p : 0 ≤ x := by positivity) (e : a + u = x • u := by module) :
      isoError (j.app a) = 0 ∧ irreg F a = 0 ∧ len ((free 𝕋 u pos).obj a) = r * X.vol u * x ^ d ∧ len ((coh 0 F).obj a) = r * X.vol u * x ^ d := by
    have c : IsConvex (a + u).1 := e ▸ Divisors.smul_mem p big.convex; have := (iso a c).1
    have l : len ((free 𝕋 u pos).obj a) = r * X.vol u * x ^ d :=
      ((Rate.Fast.len_toSpaces (hasRows 𝕋 pos) (a + u)).trans (Free.dim_module c)).trans (by rw [e, Submodule.coe_smul, X.vol_smul big.convex p]; ring)
    exact ⟨by linarith [isoError_eq (j.app a), rank_of_mono (j.app a), rank_of_epi (j.app a)], (iso a c).2, l, (rank_of_epi (j.app a)).symm.trans ((rank_of_mono _).trans l)⟩
  have := big.pos
  have le {n} (m : n ∈ range (d + 1)) : n * k + 1 + k ≤ (d + 2) * (k : ℝ) := by norm_cast; nlinarith [mem_range.1 m]
  refine ⟨(size_eq_sum ..).trans_le ((sum_le_card_nsmul _ _ _ fun n m => ?_).trans_eq (by rw [card_range, nsmul_eq_mul, Nat.cast_succ])), fun θ t => ?_⟩
  · obtain ⟨-, z, -, e⟩ := row (a := n • k • u) (n * k + 1)
    rw [sub_eq_zero.1 z, e]; gcongr; linarith [le m, k.cast_nonneg (α := ℝ)]
  have := t.1
  refine thin_le_units (by positivity) fun s m i => (sum_le_card_nsmul _ _ (r * X.vol u * (θ * ((d + 2) * k) ^ d)) fun n l => ?_).trans_eq (by simp; ring)
  obtain ⟨⟨a₁, a₂, a₃, a₄⟩, b₁, b₂, b₃, b₄⟩ := And.intro (row (a := n • k • u) (n * k + 1)) (row (a := n • k • u + θ • k • u) (n * k + 1 + θ * k))
  have e := rank_unit (u := u) (pos := pos) (Summit.Model.Over.mem_step m (n • k • u)) (i.map _)
  have f := (abs_le.1 (miss_near j (n • k • u) (n • k • u + θ • k • u) (𝕋.base.flat.all.of (θ • k • u) s))).1
  rw [add_sub_cancel_left] at e; rw [miss, miss, e, a₁, b₁, a₃, b₃, b₄] at f
  grw [lossAt_le_irreg, isoError_eq, a₂, b₂, a₄, b₄, ← le l, ← add_pow_le_linear (by positivity) k.cast_nonneg t]; linarith

end FormsAsCovers.Summit.Far.Tame
