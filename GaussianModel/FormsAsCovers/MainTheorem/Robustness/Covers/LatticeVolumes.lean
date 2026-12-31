import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.FreeLatticeLimit
import GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LatticeSlopes
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.LevelData

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open Robustness.Bridge hiding Limit Plain Whole
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

variable {P ι : Type} [Divisors P] {d e : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {Z a b : Deg H} {t x : ℝ}

structure Polarises (k : ℕ) (X : Summit.Model P d) (Z : Deg H) extends Diagonal.Fibration X where
  dim : k + toFibration.e = d
  cvx : Cvx Z
  under : ∃ n : ℕ, X.Effective ((n : ℝ) • toFibration.Z - Z.1)
  above : ∃ n > (0 : ℝ), toFibration.Z ≤ n • Z.1

namespace Polarises
variable (B : Polarises e X Z)

theorem exists_limit (c : Cvx a) : ∃ v, Tendsto (fun N : ℝ => X.vol ↑(a + N • Z) / N ^ B.e) atTop (𝓝 v) := by
  have cv {N : ℝ} (z : 0 ≤ N) := c.add (B.cvx.smul z)
  obtain ⟨v, lim⟩ : ∃ v, Tendsto (fun N : ℕ => X.vol ↑(a + (N : ℝ) • Z) / N ^ B.e) atTop (𝓝 v) := by
    obtain ⟨⟨p, eq⟩, n, l⟩ := And.intro (PolyFun.exists_line (Free.sheaf X.self one_pos H).hilbert a Z) B.under
    replace eq (N : ℕ) : X.vol ↑(a + (N : ℝ) • Z) / N ^ B.e = p.eval (N : ℝ) / (.X ^ B.e : Polynomial ℝ).eval (N : ℝ) := by
      rw [← eq, ← Nat.cast_smul_eq_nsmul ℝ, ((Free.sheaf X.self one_pos H).hilbert_eq (cv N.cast_nonneg)).trans (Free.dim_module (Y := X.self) (pos := one_pos) (cv N.cast_nonneg))]; simp
    have top := tendsto_natCast_atTop_atTop (R := ℝ)
    simp only [eq]
    obtain k | k | k := lt_trichotomy p.degree (.X ^ B.e : Polynomial ℝ).degree
    · exact ⟨_, (p.div_tendsto_atTop_zero_of_degree_lt _ k).comp top⟩
    · exact ⟨_, (p.div_tendsto_atTop_leadingCoeff_div_of_degree_eq _ k).comp top⟩
    obtain ⟨N, big, z⟩ := ((top.eventually ((p.abs_div_tendsto_atTop_atTop_of_degree_gt _ k (by simp)).eventually_gt_atTop (X.vol (a.1 + (n : ℝ) • B.Z)))).and (eventually_gt_atTop 0)).exists
    rw [← eq, abs_of_nonneg (div_nonneg (Free.vol_nonneg X (cv N.cast_nonneg)) (by positivity)), lt_div_iff₀' (by positivity)] at big
    have le (N : ℕ) : X.Effective (N • ((n : ℝ) • B.Z - Z.1)) := N.rec (.of_nonneg (zero_nsmul _).ge) fun _ h => (h.add l).mono (succ_nsmul ..).ge
    exact (big.not_ge (le_trans (Effective.vol_le ((le N).mono (le_of_eq (by push_cast; module))) (cv N.cast_nonneg) (Divisors.add_mem c (B.isConvex_Z _))) (B.vol_tiles c n z))).elim
  have key {f : ℝ → ℕ} (top : Tendsto f atTop atTop) (near : Tendsto (fun x => f x / x) atTop (𝓝 1)) : Tendsto (fun N : ℝ => X.vol ↑(a + (f N : ℝ) • Z) / N ^ B.e) atTop (𝓝 v) := by
    refine .congr' ((top.eventually_gt_atTop 0).mono fun N z => ?_) (by simpa only [one_pow, mul_one] using (lim.comp top).mul (near.pow B.e))
    simp only [Function.comp, div_pow]; field_simp
  refine ⟨v, tendsto_of_tendsto_of_tendsto_of_le_of_le' (key tendsto_nat_floor_atTop tendsto_nat_floor_div_atTop) (key tendsto_nat_ceil_atTop tendsto_nat_ceil_div_atTop) ?_ ?_⟩ <;>
    refine (eventually_ge_atTop 0).mono fun N z => div_le_div_of_nonneg_right (vol_le X (cv (by positivity)) ?_) (by positivity)
  exacts [(B.cvx.smul (sub_nonneg.2 (Nat.floor_le z))).congr, (B.cvx.smul (sub_nonneg.2 (Nat.le_ceil N))).congr]

def vol (a : Deg H) : ℝ := limUnder atTop fun N : ℝ => X.vol ↑(a + N • Z) / N ^ B.e

theorem tendsto (c : Cvx a) (z : 0 < x) (n : ℝ) : Tendsto (fun N : ℝ => X.vol ↑(a + (x * N + n) • Z) / N ^ B.e) atTop (𝓝 (x ^ B.e * B.vol a)) := by
  have top := tendsto_atTop_add_const_right _ n (tendsto_id.const_mul_atTop z)
  refine .congr' (((top.eventually_gt_atTop 0).and (eventually_gt_atTop 0)).mono fun N ⟨(p : 0 < x * N + n), q⟩ => ?_)
    (((((tendsto_const_nhds (x := n)).div_atTop tendsto_id).const_add x).trans_eq (congrArg 𝓝 (add_zero x)) |> Tendsto.pow <| B.e).mul ((tendsto_nhds_limUnder (B.exists_limit c)).comp top))
  simp only [Function.comp, id, add_zero, add_div' _ _ _ q.ne', div_pow]; field_simp

theorem vol_smul (c : Cvx a) (z : 0 < t) : B.vol (t • a) = t ^ e * B.vol a := mul_left_cancel₀ (pow_pos z B.e).ne' <|
  (tendsto_nhds_unique_of_eventuallyEq (B.tendsto (c.smul z.le) z 0) ((B.tendsto c one_pos 0).const_mul (t ^ d)) ((eventually_ge_atTop 0).mono fun N l => by
    dsimp only; rw [← mul_div_assoc, ← X.vol_smul (c.add (B.cvx.smul (by positivity))) z.le]; congr 2; push_cast; module)).trans (by simp only [← B.dim]; ring)

variable (X Z) in
def GenericFibreLe (a b : Deg H) : Prop := ∀ t > (0 : ℝ), ∃ n ≥ (0 : ℝ), X.Effective ↑(t • b + n • Z - t • a)

theorem le_of_le (l : a.1 ≤ b.1) : GenericFibreLe X Z a b := fun _ z => ⟨0, le_rfl, .of_nonneg (by simpa using smul_le_smul_of_nonneg_left l z.le)⟩

theorem GenericFibreLe.add {a' b'} (h : GenericFibreLe X Z a b) (k : GenericFibreLe X Z a' b') : GenericFibreLe X Z (a + a') (b + b') := fun t z =>
  let ⟨_, x, h⟩ := h t z; let ⟨_, y, k⟩ := k t z; ⟨_, add_nonneg x y, (h.add k).mono (le_of_eq (by push_cast; module))⟩

theorem GenericFibreLe.smul (h : GenericFibreLe X Z a b) (p : 0 < x) : GenericFibreLe X Z (x • a) (x • b) := fun t z => by simpa only [mul_smul] using h _ (mul_pos z p)

theorem vol_mono (h : GenericFibreLe X Z a b) (ca : Cvx a) (cb : Cvx b) : B.vol a ≤ B.vol b := by
  obtain ⟨n, z, h⟩ := h 1 one_pos
  simpa using le_of_tendsto_of_tendsto (B.tendsto ca one_pos 0) (B.tendsto cb one_pos n) ((eventually_ge_atTop 0).mono fun N l => div_le_div_of_nonneg_right
    (Effective.vol_le (h.mono (le_of_eq (by push_cast; module))) (ca.add (B.cvx.smul (by positivity))) (cb.add (B.cvx.smul (by positivity)))) (by positivity))

theorem vol_pos (c : Cvx a) (l : X.first ≤ a.1) : 0 < B.vol a := by
  obtain ⟨⟨v, z, big⟩, n, p, le⟩ := And.intro B.big B.above
  refine pos_of_mul_pos_right (z.trans_le (ge_of_tendsto ((B.tendsto c p 0).comp tendsto_natCast_atTop_atTop) ((eventually_gt_atTop 0).mono fun N k =>
    (le_div_iff₀ (by positivity)).2 ((big N).trans ?_)))) (by positivity)
  exact Free.vol_mono X (Divisors.add_mem X.isConvex_first (B.isConvex_Z N)) (c.add (B.cvx.smul (by positivity)))
    (add_le_add l (by push_cast; rw [add_zero, mul_comm, mul_smul]; exact smul_le_smul_of_nonneg_left le N.cast_nonneg))

end Polarises

end FormsAsCovers.Summit.Robustness.Covers
