import GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.RankFunction

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union
open Tests.Filtration hiding gap
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} [NeZero d] {e g : Point} {W : Stage F}
  {I J : W.Part} {𝒟 : Family W} {γ ρ : ℝ}

open Stage

local notation "𝐞" => Dir.by Dir.one 1

namespace Deform

variable (Δ : Deform F) [fits : Δ.Fits 𝒟]

theorem φ_comap {u : W.Endo e} {A A'} (op : 𝒟.Op u) (z : e .slow = 0) (a : 𝒟.Def g A) (b : 𝒟.Def (g + e) A') (j : 𝒟.Def (g + e) J) (h : 𝒟.NoLowSlopeAbove g A γ)
    (k : 𝒟.NoLowSlopeAbove (g + e) A' γ) (l : u.map A ≤ A') :
    Δ.φ 𝒟 g (A ⊓ u.comap J) ≤ Δ.φ 𝒟 (g + e) J + γ + 𝒟.defect u g 0 𝒟.bot A 𝒟.bot A' + 4 * 𝒟.defect u g 𝐞 𝒟.bot A 𝒟.bot A' := by
  have fine := fits.fine
  have pos t : 0 ≤ 𝒟.defect u g t 𝒟.bot A 𝒟.bot A' := add_nonneg (excess_nonneg₃ ..) (excess_nonneg₃ ..)
  have c := Δ.C₀_pos.le
  have low {g I γ} (h : 𝒟.NoLowSlopeAbove g I γ) (a) := mul_le_mul_of_nonneg_left (h.lack_le fine a) c
  have rank : Δ.rank 𝒟 g A - Δ.rank 𝒟 (g + e) A' ≤ Δ.C₀ * (12 * γ + 2 * 𝒟.defect u g 0 𝒟.bot A 𝒟.bot A' + (8 * d + 10) * 𝒟.defect u g 𝐞 𝒟.bot A 𝒟.bot A') := by
    have := (abs_le.1 (Δ.isTest.abs_value_sub_le_defect z op (.bot a.has) a (.bot b.has) b (a.bot_le fine) (b.bot_le fine) (fine.map_bot op) l)).1
    simp only [show ∀ T B g, 𝒟.saturatedValue T B g 𝒟.bot = T g 𝒟.bot by simp [Family.saturatedValue, Family.grow, Family.span_bot]] at this
    simp only [rank]
    linarith [(abs_le.1 (Δ.isTest.abs_hull_sub_saturatedValue_le a h)).2, (abs_le.1 (Δ.isTest.abs_hull_sub_saturatedValue_le b k)).1, low h a, low k b, low fits.reg.slopes.noLowSlopeAbove_bot (.bot a.has), low fits.reg.slopes.noLowSlopeAbove_bot (.bot b.has)]
  have grow : 𝒟.grow .one g A - 𝒟.grow .one (g + e) A' ≤ 𝒟.defect u g 𝐞 𝒟.bot A 𝒟.bot A' := by
    have := a.index_span (t := 𝐞) fine (.bot b.has) op (by simp) (a.bot_le fine) (b.bot_le fine) (fine.map_bot op) l
    simp only [Family.defect, Family.span_bot] at this ⊢
    exact this.ge.trans ((sub_le_self _ (excess_nonneg₃ ..)).trans (le_add_of_nonneg_right (excess_nonneg₃ ..)))
  have onto : exc (g + e + 𝐞) (𝒟.span 𝐞 A') (𝒟.span 𝐞 (u.map A ⊔ J)) ≤ 𝒟.defect u g 𝐞 𝒟.bot A 𝒟.bot A' := by
    rw [fine.span_map_sup op, add_right_comm]; exact le_add_of_nonneg_of_le (excess_nonneg₃ ..) (excess_mono₂ le_rfl (sup_le_sup_left (𝒟.span_mono _ (j.bot_le fine)) _) _)
  have small := Δ.small
  rw [Setup.C₁] at small
  have tiny : Δ.C₀ * Δ.ε ≤ 1 / 18 := by linarith [mul_nonneg d.cast_nonneg (mul_nonneg c Δ.pos)]
  linarith [Δ.φ_map op z a j, Δ.φ_sub_le (a.map_sup fine z op j) b, φ.eq_1 𝒟 Δ g A, φ.eq_1 𝒟 Δ (g + e) A', mul_le_mul_of_nonneg_left rank Δ.pos,
    mul_le_mul_of_nonneg_left grow (a := 1 - Δ.C₁ * Δ.ε) (by linarith [Δ.small]), mul_nonneg (mul_nonneg Δ.C₁_pos.le Δ.pos) (pos 𝐞), pos 0, pos 𝐞,
    mul_le_mul_of_nonneg_left small (pos 𝐞), mul_le_mul_of_nonneg_left tiny (pos 𝐞), mul_le_mul_of_nonneg_left tiny (pos 0),
    mul_le_mul_of_nonneg_left (tiny.trans (by norm_num : (1 / 18 : ℝ) ≤ 1 / 12)) ((𝒟.kernel_nonneg ..).trans (h.lack_le fine a))]

end Deform

end FormsAsCovers.Summit.Products.Lat
