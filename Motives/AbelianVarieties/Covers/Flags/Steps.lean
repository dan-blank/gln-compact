import Mathlib
import Motives.AbelianVarieties.Flags
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Cover
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter

universe u v
variable {L : Type u} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {L' : Type v} [CompleteLattice L'] [GaussianFoundations.RankLattice L'] [CompleteSpace L'] {g : ℝ → L} {a b c θ η t : ℝ} {y z : GaussianFoundations.Flag L}

def step (y : GaussianFoundations.Flag L) (t : ℝ) : L := y t

theorem step_anti (y : GaussianFoundations.Flag L) : Antitone (step y) :=
  y.antitone
@[simp] theorem step_inf (y z : GaussianFoundations.Flag L) (t : ℝ) : step (y ⊓ z) t = step y t ⊓ step z t := GaussianFoundations.Flag.inf_apply y z t
@[simp] theorem step_sup (y z : GaussianFoundations.Flag L) (t : ℝ) : step (y ⊔ z) t = step y t ⊔ step z t := GaussianFoundations.Flag.sup_apply y z t
@[simp] theorem step_shift (y : GaussianFoundations.Flag L) (s t : ℝ) : step (GaussianFoundations.Flag.shift y s) t = step y (t - s) := GaussianFoundations.Flag.shift_apply y s t
theorem step_dil (hc : 0 < c) (y : GaussianFoundations.Flag L) (t : ℝ) : step ((c : ℝ) • y) t = step y (t / c) := GaussianFoundations.Flag.smul_apply y hc t
theorem step_anchor (a t : ℝ) : step (GaussianFoundations.Flag.const a : GaussianFoundations.Flag L) t = if t ≤ a then ⊤ else ⊥ := GaussianFoundations.Flag.const_apply a t
theorem step_zero (t : ℝ) : step (0 : GaussianFoundations.Flag L) t = if t ≤ 0 then ⊤ else ⊥ := GaussianFoundations.Flag.zero_apply t
theorem step_clip (y : GaussianFoundations.Flag L) (a b t : ℝ) :
    step (clip y a b) t = if t ≤ a then ⊤ else if t ≤ b then step y t else ⊥ := by
  unfold FiniteCoverTheory.Flags.clip
  rw [step_sup, step_inf, step_anchor, step_anchor]
  split_ifs
  exacts [sup_top_eq _, (sup_bot_eq _).trans (inf_top_eq _), sup_top_eq _, (sup_bot_eq _).trans (inf_bot_eq _)]
theorem step_push (f : GaussianFoundations.Flag.Map L L') (y : GaussianFoundations.Flag L) (t : ℝ) : step (GaussianFoundations.Flag.map y f) t = f (step y t) :=
  GaussianFoundations.Flag.map_apply y f t
theorem step_eq_top (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (ht : t ≤ a) : step y t = ⊤ := FiniteCoverTheory.Flags.InCap.cut_top h ht
theorem step_eq_bot (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (ht : b < t) : step y t = ⊥ := FiniteCoverTheory.Flags.InCap.cut_bot h ht
theorem le_step_add₂ (y z : GaussianFoundations.Flag L) (a b : ℝ) : step y a ⊓ step z b ≤ step (y + z) (a + b) :=
  GaussianFoundations.Flag.add_le_iff.1 le_rfl a b

structure Steps {V : Type*} [PartialOrder V] [BoundedOrder V] (a b : ℝ) (g : ℝ → V) : Prop where
  anti : Antitone g
  top : ∀ t < a, g t = ⊤
  bot : ∀ t > b, g t = ⊥

namespace Steps
theorem tame (h : Steps a b g) : GaussianFoundations.Flag.Tame g :=
  .of_bounded h.anti (h.top (a - 1) (sub_one_lt a)) (h.bot (b + 1) (lt_add_one b))
theorem comp (h : Steps a b g) (f : GaussianFoundations.Flag.Map L L') : Steps a b (f ∘ g) :=
  ⟨fun _ _ l => f.mono (h.anti l), fun t p => (congrArg f (h.top t p)).trans f.top, fun t p => (congrArg f (h.bot t p)).trans f.bot⟩
end Steps

@[simp] theorem ofSteps_step (y : GaussianFoundations.Flag L) (h : GaussianFoundations.Flag.Tame (step y)) : GaussianFoundations.Flag.reg (step y) h = y :=
  GaussianFoundations.Flag.ext_ae (GaussianFoundations.Flag.reg_ae h)
theorem len_eq_integral (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (hab : a ≤ b) :
    GaussianFoundations.Flag.mean y = a * GaussianFoundations.rk (⊤ : L) + ∫ t in a..b, GaussianFoundations.rk (step y t) :=
  FiniteCoverTheory.Flags.len_eq_integral h hab
theorem gap_eq_integral (y z : GaussianFoundations.Flag L) : GaussianFoundations.Flag.excess y z 0 = ∫ t, GaussianFoundations.exc (step y t) (step z t) :=
  (y.integrates_excess₂ z).eq.symm ▸ by simp only [GaussianFoundations.Flag.excess, sub_zero]
theorem d1_eq_integral (y z : GaussianFoundations.Flag L) : dist₁ y z = ∫ t, dist (step y t) (step z t) :=
  (y.integrates_dist z).eq.symm
theorem pair_eq_integral (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (hab : a ≤ b) (z : GaussianFoundations.Flag L) :
    GaussianFoundations.Flag.pair y z = a * GaussianFoundations.Flag.mean z + ∫ t in a..b, GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind (step y t)) z :=
  FiniteCoverTheory.Flags.pair_eq_integral h hab z
theorem pair_indic (h : y ∈ Set.Icc (GaussianFoundations.Flag.const a) (GaussianFoundations.Flag.const b)) (hab : a ≤ b) (X : L) :
    GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) y = a * GaussianFoundations.rk X + ∫ t in a..b, GaussianFoundations.rk (X ⊓ step y t) :=
  FiniteCoverTheory.Flags.pair_indic h hab X

end Cover
