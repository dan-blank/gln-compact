import GaussianModel.Foundations.Flag.Main

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Mixing
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set
variable {A B : Type*} [Lattice A] [BoundedOrder A] [RankLattice A] [Lattice B] [BoundedOrder B] [RankLattice B]

structure Gentle (T : GaussianFoundations.Flag A → GaussianFoundations.Flag A) : Prop where
  mono : Monotone T
  mean (F) : (T F).mean = F.mean
  shift (F : GaussianFoundations.Flag A) (a) : T (F.shift a) = (T F).shift a

namespace Gentle
variable {T : GaussianFoundations.Flag A → GaussianFoundations.Flag A} (h : Gentle T) (F G : GaussianFoundations.Flag A)
include h

theorem dist_le : dist (T F) (T G) ≤ dist F G := by
  rw [dist_eq_inf, dist_eq_inf, h.mean, h.mean, ← h.mean (F ⊓ G)]; gcongr; exact h.mono.map_inf_le _ _

end Gentle

structure Embeds (f : Map A B) : Prop where
  scales : ∃ c, f.Scales c
  inf (a b) : f (a ⊓ b) = f a ⊓ f b

theorem law_sup_shift_inf_shift (F M : GaussianFoundations.Flag A) {a : ℝ} (h : 0 ≤ a) :
    ((F ⊔ M.shift (-a)) ⊓ M.shift a).law = (joint F M).map fun p => min (max p.1 (p.2 - a)) (p.2 + a) := law_eq _ fun t => by
  have u := measureReal_union_add_inter (μ := joint F M) (s := {p | t ≤ p.1 ∨ t + a ≤ p.2}) (t := {p | t - a ≤ p.2}) (by measurability)
  have v := rk_sup_add_inf (F t ⊔ M (t + a)) (M (t - a))
  rw [show _ ∪ _ = {p : ℝ × ℝ | t ≤ p.1 ∨ t - a ≤ p.2} by ext; simp only [mem_union, mem_ofPred_eq]; clear u v; grind, joint_or, joint_or, joint_right] at u
  rw [sup_assoc, sup_of_le_right (M.step_le (by linarith))] at v
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, show _ ⁻¹' Ici t = {p : ℝ × ℝ | t ≤ p.1 ∨ t + a ≤ p.2} ∩ {p | t - a ≤ p.2} by ext; simp [le_sub_iff_add_le]]
  simp only [Flag.inf_apply, Flag.sup_apply, shift_apply, sub_neg_eq_add]; linarith

theorem moments {F : GaussianFoundations.Flag A} {J : Measure (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} (h : F.law = J.map φ) (m : Measurable φ := by fun_prop) :
    (Integrable φ J ∧ F.mean = ∫ p, φ p ∂J) ∧ Integrable (φ · ^ 2) J ∧ ‖F‖ ^ 2 = ∫ p, φ p ^ 2 ∂J :=
  ⟨⟨(h ▸ F.integrable).comp_measurable m, by rw [mean, h, integral_map m.aemeasurable (by fun_prop)]⟩,
    (h ▸ F.integrable_sq).comp_measurable m, by rw [norm_sq, h, integral_map m.aemeasurable (by fun_prop)]⟩

structure Reflects (g : Map A A) : Prop extends g.IsEmb where
  twice (a) : g (g a) = a

variable {g : Map A A} {g' : Map B B} {f : Map A B} {w : ℝ}

theorem Reflects.embeds (h : Reflects g) : Embeds g := ⟨⟨_, h.scales⟩, h.inf⟩
theorem Reflects.map_map (h : Reflects g) (F : GaussianFoundations.Flag A) : (F.map g).map g = F := by ext; apply h.twice

theorem Reflects.integral_le (h : Reflects g) {F : GaussianFoundations.Flag A} {φ ψ : ℝ × ℝ → ℝ} (i : Integrable φ (joint F (F.map g)))
    (j : Integrable ψ (joint F (F.map g))) (l : ∀ s t, φ (s, t) + φ (t, s) ≤ ψ (s, t) + ψ (t, s)) :
    ∫ p, φ p ∂joint F (F.map g) ≤ ∫ p, ψ p ∂joint F (F.map g) := by
  have e : MeasurePreserving Prod.swap (joint F (F.map g)) (joint F (F.map g)) := ⟨by fun_prop, by rw [← joint_swap, ← h.joint, h.map_map]⟩
  have i' := e.integrable_comp_of_integrable i
  have j' := e.integrable_comp_of_integrable j
  have := integral_mono (i.add i') (j.add j') fun p => l p.1 p.2
  rw [integral_add' i i', integral_add' j j'] at this
  simp only [Function.comp_apply, e.integral_comp MeasurableEquiv.prodComm.measurableEmbedding] at this; linarith

variable [CompleteSpace A] [CompleteSpace B] (F G : GaussianFoundations.Flag A)

theorem joint_add : joint F (F + G) = (joint F G).map fun p => (p.1, p.1 + p.2) := joint_eq_map _ _ (by fun_prop) fun s t => by
  have a := (isQuot_induce (bot_le (a := F s))).map_add (y := F) (z := G) (by simp) (meanOn_add_of_pair (by simp [pair_add_self, Flag.pair_comm G]) s)
  have b : joint (F.map (induce ⊥ (F s))) (G.map (induce ⊥ (F s))) = (joint F G).restrict {p | s ≤ p.1} := joint_eq _ _ fun u v => by
    rw [map_apply, map_apply, ← induce_bot_inf, rk_induce bot_le, inf_right_comm, ← F.antitone.map_sup, ← joint_and, measureReal_restrict_apply (by measurability)]
    simp only [inf_bot_eq, rk_bot, sub_zero]; congr 1; ext; simp [-Ici_prod_Ici, and_right_comm]
  have := congrArg (fun H => rk (H t)) a
  rw [rk_add, b, map_apply, rk_induce bot_le, measureReal_restrict_apply' (by measurability), inter_comm, inf_comm] at this
  exact this.symm.trans (by simp)

variable (g w) in
def T : GaussianFoundations.Flag A := (F ⊔ ((2⁻¹ : ℝ) • (F + F.map g)).shift (-(w / 2))) ⊓ ((2⁻¹ : ℝ) • (F + F.map g)).shift (w / 2)

theorem joint_mid (a : ℝ) : joint F (((2⁻¹ : ℝ) • (F + G)).shift a) = (joint F G).map fun p => (p.1, 2⁻¹ * (p.1 + p.2) + a) := by
  have := joint_comp F (F + G) .id ((Score.add a).comp (.mul (c := 2⁻¹) (by simp)))
  rw [comp_id, joint_add, Measure.map_map (by fun_prop) (by fun_prop)] at this
  rwa [smul_eq _ (by simp), Flag.shift, comp_comp]

theorem law_T (p : 0 ≤ w) : (T g w F).law = (joint F (F.map g)).map fun p => min (max p.1 (2⁻¹ * (p.1 + p.2) - w / 2)) (2⁻¹ * (p.1 + p.2) + w / 2) := by
  have := joint_mid F (F.map g) 0
  simp only [shift_zero, add_zero] at this
  rw [T, law_sup_shift_inf_shift _ _ (by positivity), this, Measure.map_map (by fun_prop) (by fun_prop)]; rfl

namespace Reflects
variable (h : Reflects g) (p : 0 ≤ w)
include h p

theorem gentle : Gentle (T g w) where
  mono F G l := by
    have : (2⁻¹ : ℝ) • (F + F.map g) ≤ (2⁻¹ : ℝ) • (G + G.map g) := comp_mono _ (add_le_add l (map_mono g l))
    exact inf_le_inf (sup_le_sup l (comp_mono _ this)) (comp_mono _ this)
  mean F := by
    have ⟨⟨i, e⟩, _⟩ := moments (law_T (g := g) F p)
    rw [e, ← mean_fst F (F.map g)]
    exact (h.integral_le i (integrable_fst ..) (by grind)).antisymm (h.integral_le (integrable_fst ..) i (by grind))
  shift F a := by
    rw [T, T, map_shift, shift_add, add_shift, shift_shift, smul_shift _ (by simp)]
    ext; simp only [Flag.inf_apply, Flag.sup_apply, shift_apply]; ring_nf

end Reflects

variable {σ ι : Type*} {g : σ → Map A A} {g' : σ → Map B B} (l : List σ)

def smooth (g : σ → Map A A) (w : ℝ) (l : List σ) (F : GaussianFoundations.Flag A) : GaussianFoundations.Flag A := l.foldr (fun s => T (g s) w) F

@[simp] theorem smooth_nil : smooth g w [] F = F := rfl
@[simp] theorem smooth_cons (s) : smooth g w (s :: l) F = T (g s) w (smooth g w l F) := rfl

variable (h : ∀ s, Reflects (g s)) (p : 0 ≤ w)
include h p

end Maass.HardSubspace₂.SeparatingFlags₂.Mixing
