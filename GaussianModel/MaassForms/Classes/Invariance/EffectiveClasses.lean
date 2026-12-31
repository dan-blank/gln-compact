import GaussianModel.MaassForms.Classes.Invariance.IntersectionFactorisation
import GaussianModel.MaassForms.Variety.Roof.Main

noncomputable section
namespace Maass.Varieties
open GaussianFoundations Filter Topology

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι} {ξ η : 𝓕.Cl}
  {c : 𝓕.Chow} {t δ : ℝ} {X Y : ∀ n, Sys (Ω n)}

def Effective (ξ : 𝓕.Cl) : Prop := ∀ᶠ k in 𝓕.slow, 0 ≤ (𝓕.scale k).num (𝓕.up k ξ)

variable [Nonempty ι]

theorem effective_of_nonneg (h : 0 ≤ ξ) : Effective ξ := (up_mono h).mono fun _ h => by simpa using num_mono h

theorem Nef.effective (h : Nef ξ) : Effective ξ := effective_of_nonneg h.nonneg

theorem effective_iff_precedes (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : Effective (𝓕.cls Y - 𝓕.cls X) ↔ 𝓕.Precedes X Y := by
  refine ⟨fun h => precedes_of_moving x y (Eventually.mono h fun k h ξ n => ?_), fun h => ?_⟩
  · rw [mul_comm]; exact num_nonneg_iff.1 h _ ((Moving.of n).pow _)
  · filter_upwards [h.slow, up_cls x, up_cls y, x.slow, y.slow] with k h a b x y
    simpa [a, b] using num_le_iff.2 fun _ => h.inter_le x.rational y.rational

theorem eventually_vol_up (ξ : 𝓕.Cl) : ∀ᶠ k in 𝓕.slow, (𝓕.scale k).vol (𝓕.up k ξ) = 𝓕.vol ξ :=
  (inter_up ((ξ : 𝓕.Chow) ^ Fintype.card ι)).mono fun _ h => congrArg (· / _) (by simpa using h)

variable (𝓕) in
theorem eventually_up_rulings : ∀ᶠ k in 𝓕.slow, 𝓕.up k 𝓕.rulings = (𝓕.scale k).rulings :=
  (eventually_all.2 𝓕.up_ruling).mono fun _ h => by simp [rulings, h]

theorem exists_vol_add_lt (h : 𝓕.vol ξ < t) (η : 𝓕.Cl) : ∃ ε > (0 : ℝ), 𝓕.vol (ξ + ε • η) < t :=
  (ContinuousAt.eventually_lt (f := fun ε : ℝ => 𝓕.vol (ξ + ε • η)) (g := fun _ => t)
    (by simpa only [vol, Cl.coe_add, Cl.coe_smul] using ((Invariance.continuous_pow ..).div_const _).continuousAt) continuousAt_const (by simpa)).exists_gt

theorem exists_cls_sub_cls (ξ : 𝓕.Cl) : ∃ X Y, 𝓕.Rational X ∧ 𝓕.Rational Y ∧ ξ = 𝓕.cls Y - 𝓕.cls X := by
  obtain ⟨_, _, a, b, rfl⟩ := ξ.exists_sub
  obtain ⟨Y, y, rfl⟩ := a.exists_cls; obtain ⟨X, x, rfl⟩ := b.exists_cls
  exact ⟨X, Y, x, y, rfl⟩

namespace Effective

@[simp] theorem zero : Effective (0 : 𝓕.Cl) := effective_of_nonneg le_rfl

theorem add (h : Effective ξ) (h' : Effective η) : Effective (ξ + η) := (Eventually.and h h').mono fun _ h => by simpa using add_nonneg h.1 h.2

theorem smul (h : Effective ξ) (p : 0 ≤ t) : Effective (t • ξ) := Eventually.mono h fun _ h => by simpa using smul_nonneg p h

theorem up (h : Effective ξ) : ∀ᶠ k in 𝓕.slow, Effective (𝓕.up k ξ) := by
  obtain ⟨X, Y, x, y, rfl⟩ := exists_cls_sub_cls ξ
  filter_upwards [((effective_iff_precedes x y).1 h).slow, up_cls x, up_cls y, x.slow, y.slow] with k h a b x y
  rwa [map_sub, a, b, effective_iff_precedes x.rational y.rational]

end Effective

theorem eventually_effective (ξ : 𝓕.Cl) : ∀ᶠ t : ℝ in atTop, Effective (t • 𝓕.rulings - ξ) := by
  obtain ⟨Y, X, -, x, rfl⟩ := exists_cls_sub_cls ξ
  have p : 0 < 𝓕.inter ((𝓕.rulings : 𝓕.Chow) ^ Fintype.card ι) := by
    have : 𝓕.vol 𝓕.rulings = 1 := by simpa [rulings] using 𝓕.vol_sum_rulings 1
    rw [eq_of_div_eq_one this]; positivity
  obtain ⟨m, d⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  filter_upwards [eventually_gt_atTop 0, (tendsto_id.atTop_mul_const p).eventually_gt_atTop
    ((m + 1) * 𝓕.inter ((𝓕.rulings : 𝓕.Chow) ^ m * 𝓕.cls X))] with t t0 l
  obtain ⟨V, v, e⟩ := (𝓕.nef_rulings.smul t0.le).exists_cls
  have := (siu_theorem x v (mul_pos (pow_pos t0 m) (sub_pos.2 l)) (by simp [e, d, smul_pow]; ring_nf; rfl)).1
  convert ((effective_iff_precedes x v).2 this).add (Nef.cls Y).effective using 1; rw [e]; abel

end Maass.Varieties
