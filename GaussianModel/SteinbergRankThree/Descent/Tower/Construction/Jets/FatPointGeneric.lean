import GaussianModel.RankTwo.Multipliers.Jets.GenericPoint
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.SchwarzLemma

namespace RankTwoForms.MovingFatPoint
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology SubsystemClass Hulls

variable {K : Ground} {O : Origin₃ K} {B : Ball} {u : ℕ → ℕ} {T : MovingFatPoint O B u} {X Y P : ℕ → Sys (Fun K.k)} {ε Λ : ℝ}

theorem mass_pos (T : MovingFatPoint O B u) (n) : 0 < T.mass n := mul_pos (mul_pos T.small.weight_pos (T.frame.isPad.unit_pos n)) (T.probe n).pos

theorem schwarz (T : MovingFatPoint O B u) (x : (K.scaled u).Rational X) (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, letI p := T.probe n; ∀ N A C D R, sys N A = X n →
    On p.sitesᶜ N → On p.sitesᶜ A → On p.sitesᶜ C → On p.sitesᶜ D → K.S.V.const C → K.S.V.const D → K.S.V.field R → C ≤ N → R ≤ p.part ⊓ N →
      T.mass n * (exc C (A ⊓ N ⊔ D) - ε * exc N A) ≤ exc (p.part ⊓ C) (R ⊔ D) + 3 * (O.weight B * T.frame.κ n * O.fibreImageRankLeak B (u n) R (p.part ⊓ N) (p.kernel ⊔ A)) := by
  filter_upwards [T.small.schwarz_piece T.top T.frame x e] with n k N A C D R s on oa oc od c d r l l'
  unfold mass
  linarith only [k _ _ _ N A C D R (T.eq n) s (T.probe n).on_part (T.probe n).on_kernel on oa oc od c d r l l']

theorem eventually_abs_excess_le₂ (T : MovingFatPoint O B u) (x : (K.scaled u).Rational X) (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, letI p := T.probe n; ∀ N A C R θ, sys N A = X n →
    On p.sitesᶜ N → On p.sitesᶜ A → On p.sitesᶜ C → K.S.V.const C → K.S.V.field R → C ≤ N → R ≤ p.part ⊓ N →
    O.fibreImageRankLeak B (u n) R (p.part ⊓ N) (p.kernel ⊔ A) ≤ θ * (exc p.part p.kernel * exc N A) → exc (p.part ⊓ N) R ≤ (1 + ε) * (T.mass n * exc N A) →
      |exc (p.part ⊓ C) R - T.mass n * exc C A| ≤ (3 * θ + 2 * ε) * (T.mass n * exc N A) := by
  filter_upwards [x.over, T.schwarz x e] with n o k N A C R θ s on oa oc c r l l' leak cor
  have ⟨kn, _, p⟩ := Sys.over_sys.1 (s ▸ o)
  have lo := k N A C ⊥ R s on oa oc (Class.bot _) c (Class.bot _) r l l'
  have hi := (k N A N C R s on oa on oc kn c r le_rfl l').trans (add_le_add (excess_mono₃ le_rfl (sup_le_sup_left (inf_le_right (a := (T.probe n).part)) R)) le_rfl)
  rw [sup_bot_eq, sup_bot_eq, inf_comm A, excess_inf_right_of_le₂ l] at lo
  rw [exc_sup_eq_sub_of_le l, exc_sup_eq_sub_of_le (inf_le_inf_left _ l), excess_inf_self₂, inf_comm A, excess_inf_right_of_le₂ l] at hi
  replace leak := mul_le_mul_of_nonneg_left leak (mul_pos T.small.weight_pos (T.frame.isPad.unit_pos n)).le
  have pos := mul_pos e (mul_pos (T.mass_pos n) p)
  unfold mass at *
  exact abs_le.2 ⟨by linarith only [lo, leak, pos], by linarith only [hi, leak, cor]⟩

theorem fibreImageRankLeak_value_of_tendsto (r : (K.scaled u).Rational X)
    (hull : Tendsto (fun n => (sys (T.probe n).source (T.probe n).kernel * X n).hull K.S.V.const (T.probe n).price / (T.probe n).price) (hyperfilter ℕ) (𝓝 0))
    (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, letI p := T.probe n; ∀ N A, sys N A = X n → On p.sitesᶜ N → On p.sitesᶜ A →
    O.fibreImageRankLeak B (u n) (p.value N A) (p.part ⊓ N) (p.kernel ⊔ A) ≤ ε * (exc p.part p.kernel * exc N A) := by
  have a := O.tendsto_error K.centre B u (X := fun n => K.centre.freeze (subsystemClassMk (T.probe n).ideal (T.probe n).source (T.probe n).kernel)) <|
    .of_forall fun n => by simpa only [Centre.freeze_subsystemClassMk _ (T.probe n).ideal_mem] using (T.probe n).moving_ideal.isOver K.centre (T.probe n).source_pos
  have b := O.tendsto_error K.centre B u (X := fun n => K.centre.subsystemClassMap (subsystemClassMk (T.probe n).part (T.probe n).source (T.probe n).kernel)) <| .of_forall fun n => by
    simpa only [SitedFieldEmbedding.subsystemMap_subsys, K.centre.const_value (T.probe n).part_mem] using (T.probe n).moving_part.isOver K.centre (T.probe n).source_pos
  rw [T.vanishes] at a
  rw [T.generates] at b
  obtain ⟨δ, d, small⟩ : ∃ δ > 0, 3 * δ = ε * (1 - δ) := ⟨ε / (3 + ε), by positivity, by field_simp; ring⟩
  filter_upwards [r.over, a.eventually_le_const d, b.eventually_const_le (sub_lt_self 1 d), hull.eventually_le_const d] with n o a b hull N A s on oa
  generalize T.probe n = p at *
  have ⟨c, f, r⟩ := Sys.over_sys.1 (s ▸ o)
  replace a := (O.fibreImageRankLeak_def ..).trans_le (mul_le_mul_of_nonneg_left a p.source_pos.le)
  rw [← Centre.freeze_const _ p.part_mem] at b
  replace b := (mul_le_mul_of_nonneg_left b p.source_pos.le).trans_eq (O.fibreImageRankLeak_def ..).symm
  have m := p.isMinimiser c A
  have fk := Class.sup _ p.kernel_mem f
  rw [← s, sys_mul p.on_source p.on_kernel on oa, Sys.hull_sys, excess_inf_sup_of_on_compl₂ p.on_source p.on_kernel on oa, div_right_comm, div_le_iff₀ (mul_pos p.source_pos r)] at hull
  have mr := Ground.Moving.of_const m.mem m.source fk m.le
  have mi : K.Moving (p.ideal ⊓ N) _ _ := ⟨Class.inf _ p.ideal_mem (K.S.V.le c), m.source, fk, inf_le_inf_right _ p.ideal_le⟩
  have h₁ := (O.fibreImageRankLeak_le_exc_of_const B (u n) mr m.mem).trans (((le_div_iff₀' p.price_pos).2 m.mul_share_le).trans hull)
  have h₂ := (O.fibreImageRankLeak_mono B (u n) (p.value_mem c A) (mi.sup mr) inf_le_right).trans (O.fibreImageRankLeak_sup_le B _ mi mr)
  have h₃ := (O.fibreImageRankLeak_le_and_le_add_sub B (u n) (p.moving_value c f) m.source (inf_le_inf_right _ p.part_le)).2
  rw [O.fibreImageRankLeak_mul B _ p.moving_ideal c f p.on_ideal p.on_source p.on_kernel on oa] at h₂
  rw [O.fibreImageRankLeak_mul B _ p.moving_part c f p.on_part p.on_source p.on_kernel on oa, excess_inf_sup_of_on_compl₂ p.on_part p.on_kernel on oa] at h₃
  linear_combination h₁ + h₂ + h₃ + exc N A * (a + b + excess_mono₃ p.part_le (le_refl p.kernel) + exc p.source p.kernel * small +
    ε * b.trans (O.fibreImageRankLeak_le_exc_of_const B _ p.moving_part p.part_mem))

namespace Serves
variable (x : T.Serves X)
include x

theorem over_jets : (K.scaled u).Over (T.jets X) := by
  filter_upwards [x.rational.over, x.rank.eventually_const_lt one_pos] with n o r
  obtain ⟨N, A, S, -, d, a, b, e⟩ := (X n).exists_off (T.probe n).countable
  have c := (Sys.over_sys.1 (e ▸ o)).1
  rw [div_pos_iff_of_pos_right (mul_pos (T.mass_pos n) o.pos)] at r
  rw [jets, ← e, Probe.jets_sys _ c (On.compl a d) (On.compl b d)] at r ⊢
  exact Sys.over_sys.2 ⟨Class.inf _ (T.probe n).part_mem c, Probe.value_mem _ c _, Sys.rank_sys (Ω := Fun K.k) .. ▸ r⟩

theorem corank (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, letI p := T.probe n; ∀ N A, sys N A = X n → On p.sitesᶜ N → On p.sitesᶜ A →
    exc (p.part ⊓ N) (p.value N A) ∈ Set.Icc ((1 - ε) * (T.mass n * exc N A)) ((1 + ε) * (T.mass n * exc N A)) := by
  filter_upwards [x.rational.over, x.rank.eventually_const_le (sub_lt_self 1 e), x.rank.eventually_le_const (lt_add_of_pos_right 1 e)] with n o lo hi N A s a b
  have ⟨c, _, p⟩ := Sys.over_sys.1 (s ▸ o)
  rw [jets, ← s, Probe.jets_sys _ c a b, Sys.rank_sys, Sys.rank_sys] at lo hi
  exact ⟨(le_div_iff₀ (mul_pos (T.mass_pos n) p)).1 lo, (div_le_iff₀ (mul_pos (T.mass_pos n) p)).1 hi⟩

theorem fibreImageRankLeak_value (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, letI p := T.probe n; ∀ N A, sys N A = X n → On p.sitesᶜ N → On p.sitesᶜ A →
    O.fibreImageRankLeak B (u n) (p.value N A) (p.part ⊓ N) (p.kernel ⊔ A) ≤ ε * (exc p.part p.kernel * exc N A) := T.fibreImageRankLeak_value_of_tendsto x.rational x.hull e

theorem exc_le_fibreImageRankLeak (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, letI p := T.probe n; ∀ N A R, sys N A = X n → On p.sitesᶜ N → On p.sitesᶜ A →
    K.S.V.field R → R ≤ p.part ⊓ N →
      exc R (p.value N A) ≤ 3 * (O.weight B * T.frame.κ n * O.fibreImageRankLeak B (u n) R (p.part ⊓ N) (p.kernel ⊔ A)) + ε * (T.mass n * exc N A) := by
  have d : 0 < ε / 5 := by positivity
  filter_upwards [x.rational.over, x.corank d, x.fibreImageRankLeak_value d, T.schwarz x.rational d] with n o cor leak sch N A R s on oa r l
  have ⟨c, f, _⟩ := Sys.over_sys.1 (s ▸ o)
  have v := (T.probe n).moving_value c f
  have m : K.Moving R _ _ := ⟨r, v.source, v.kernel, l⟩
  have k := sch N A N ⊥ _ s on oa on (Class.bot _) c (Class.bot _) (v.sup m).part le_rfl (v.sup m).le
  rw [sup_bot_eq, sup_bot_eq, excess_inf_self₂, exc_sup_eq_sub_of_le l] at k
  have := T.small.weight_pos
  have := T.frame.isPad.unit_pos n
  linear_combination (norm := (unfold mass; linarith only)) k + (cor N A s on oa).2 + 3 * (O.weight B * T.frame.κ n) * (O.fibreImageRankLeak_sup_le B (u n) v m + leak N A s on oa)

theorem dist_le_fibreImageRankLeak (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, letI p := T.probe n; ∀ N A R, sys N A = X n → On p.sitesᶜ N → On p.sitesᶜ A →
    K.S.V.field R → R ≤ p.part ⊓ N → dist (p.value N A) R ≤
      6 * (O.weight B * T.frame.κ n * O.fibreImageRankLeak B (u n) R (p.part ⊓ N) (p.kernel ⊔ A)) + exc (p.part ⊓ N) R - (1 - ε) * (T.mass n * exc N A) := by
  have d : 0 < ε / 3 := by positivity
  filter_upwards [x.rational.over, x.corank d, x.exc_le_fibreImageRankLeak d] with n o cor k N A R s on oa r l
  have cor := (cor N A s on oa).1
  rw [excess_of_ge₂ ((T.probe n).value_le (Sys.over_sys.1 (s ▸ o)).1 A)] at cor
  rw [_root_.dist_comm, dist_eq_two_mul_excess, excess_of_ge₂ l]
  linarith only [cor, k N A R s on oa r l]

theorem eventually_excess_value₂ (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, letI p := T.probe n; ∀ N A C, sys N A = X n → On p.sitesᶜ N → On p.sitesᶜ A → On p.sitesᶜ C →
    K.S.V.const C → C ≤ N → |exc (p.part ⊓ C) (p.value N A) - T.mass n * exc C A| ≤ ε * (T.mass n * exc N A) := by
  have d : 0 < ε / 5 := by positivity
  filter_upwards [x.rational.over, x.corank d, x.fibreImageRankLeak_value d, T.eventually_abs_excess_le₂ x.rational d] with n o cor leak k N A C s on oa oc c l
  have kn := (Sys.over_sys.1 (s ▸ o)).1
  exact (k N A C _ _ s on oa oc c (Probe.value_mem _ kn A) l (Probe.value_le _ kn A) (leak N A s on oa) (cor N A s on oa).2).trans_eq (by ring)

end Serves

theorem Line.line (x : T.Line X) : (K.scaled u).Line X := by simpa using (x.counts 0).line

theorem Line.dist_value (x : T.Line X) (l : T.vol X < Λ) (e : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, letI p := T.probe n; ∀ N A H R, sys N A = X n →
    On p.sitesᶜ N → On p.sitesᶜ A → subsystemClassMk H (p.part ⊓ N) (p.kernel ⊔ A) = O.moving B (u n) * full (T.frame.sys n * X n) →
    IsMinimiser K.S.V.const (Λ * T.frame.κ n) (p.part ⊓ N) (p.kernel ⊔ A) R → dist (p.value N A) (H ⊔ R) ≤ ε * (T.mass n * exc N A) := by
  have d : 0 < ε / 8 := by positivity
  filter_upwards [(T.frame.line.mul x.line).over, T.small.mass T.top T.frame x.line (by simpa only [pow_one] using x.counts 1) l d, x.dist_le_fibreImageRankLeak d]
    with n o mass k N A H R s on oa h r
  have m := (O.moving_of_eq B _ o h).1
  replace m := m.sup (.of_const r.mem m.source m.kernel r.le)
  have ⟨_, leak, cor⟩ := mass _ _ _ R h r
  rw [excess_inf_sup_of_on_compl₂ (T.probe n).on_part (T.probe n).on_kernel on oa] at leak cor
  have := T.small.weight_pos
  have := T.frame.isPad.unit_pos n
  linear_combination (norm := (unfold MovingFatPoint.mass; linarith only)) k N A _ s on oa m.part m.le + (abs_le.1 cor).2 + 6 * (O.weight B * T.frame.κ n) * leak

end RankTwoForms.MovingFatPoint
