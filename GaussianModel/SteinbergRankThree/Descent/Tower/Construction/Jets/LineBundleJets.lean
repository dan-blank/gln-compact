import GaussianModel.RankTwo.Multipliers.Jets.Taylor.Slopes
import GaussianModel.RankTwo.Multipliers.Jets.Taylor.TriangleInequality
import GaussianModel.RankTwo.Multipliers.Jets.GenericPoint
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.SmallBalls.RadiusContinuity
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.FatPointGeneric
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.Taylor.Basic

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology SubsystemClass

variable {K : Ground} {O : Origin₃ K} {B B' : Ball} {u : ℕ → ℕ} {X : ℕ → Sys (Fun K.k)} {Λ v : ℝ}

namespace MovingFatPoint.Line
variable {T : MovingFatPoint O B u} (x : T.Line X)
include x

theorem exists_taylor (l : T.vol X < Λ) {N A : ℕ → (Fun K.k).Sub Unit} (h : ∀ᶠ n in hyperfilter ℕ, sys (N n) (A n) = X n ∧ On (T.probe n).sitesᶜ (N n) ∧ On (T.probe n).sitesᶜ (A n)) :
    ∃ J : Taylor (O.prod B.members) u (T.frame.sys * X), (∀ n, J.source n = (T.probe n).part ⊓ N n ∧ J.kernel n = (T.probe n).kernel ⊔ A n ∧ J.price n = Λ * T.frame.κ n) ∧
      (∀ᶠ n in hyperfilter ℕ, J.unit n = Λ / O.weight B * (T.mass n * (X n).rank)) ∧
      ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, dist ((T.probe n).value (N n) (A n)) (J.ker B.radius n) ≤ ε * J.unit n := by
  have w := T.small.weight_pos
  have p := (Varieties.Growth.vol_nonneg (.cls _)).trans_lt l
  obtain ⟨H, t⟩ := (h.mono fun n h => O.exists_isTaylor (s := B.members) (m := u n) (X := T.frame.sys n * X n) <|
    (sys_mul (T.probe n).on_part (T.probe n).on_kernel h.2.1 h.2.2).symm.trans (by rw [T.eq, h.1]; ac_rfl)).choice
  let J : Taylor (O.prod B.members) u (T.frame.sys * X) := ⟨H, _, _, fun n => minimiser K.S.V.const (Λ * T.frame.κ n) ((T.probe n).part ⊓ N n) ((T.probe n).kernel ⊔ A n),
    (Λ * T.frame.κ ·), T.top, x.rational.over.mono fun n => (T.frame.over n).mul, t, (h.and x.rational.over).mono fun n h =>
      isMinimiser (Class.inf _ (T.probe n).part_mem (Sys.over_sys.1 (h.1.1 ▸ h.2)).1) (mul_pos p (T.frame.isPad.unit_pos n)).le _⟩
  have unit : ∀ᶠ n in hyperfilter ℕ, J.unit n = Λ / O.weight B * (T.mass n * (X n).rank) := h.mono fun n h => by
    simp only [Taylor.unit, J, mass, ← h.1, Sys.rank_sys, excess_inf_sup_of_on_compl₂ (T.probe n).on_part (T.probe n).on_kernel h.2.1 h.2.2]; field_simp
  refine ⟨J, fun _ => ⟨rfl, rfl, rfl⟩, unit, fun ε e => ?_⟩
  filter_upwards [x.dist_value l (ε := ε * (Λ / O.weight B)) (by positivity), h, t, J.isMinimiser, unit] with n d h t i e
  exact (d _ _ _ _ h.1 h.2.1 h.2.2 t.subsystemClassMk_eq₃ i).trans_eq (by rw [e, mul_assoc, ← h.1, Sys.rank_sys])

theorem exists_near (l : T.vol X < Λ) : ∃ (J : Taylor (O.prod B.members) u (T.frame.sys * X)) (A : ℕ → _), (∀ n, J.price n = Λ * T.frame.κ n) ∧
    (∀ᶠ n in hyperfilter ℕ, sys (J.source n) (A n) = T.jets X n) ∧ (∀ C > Λ / O.weight B, ∀ᶠ n in hyperfilter ℕ, J.unit n ≤ C * exc (J.source n) (A n)) ∧
    ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, dist (J.source n ⊓ A n) (J.ker B.radius n) ≤ ε * J.unit n := by
  choose N A S _ d on oa e using fun n => (X n).exists_off (T.probe n).countable
  obtain ⟨J, eq, unit, near⟩ := x.exists_taylor l (.of_forall fun n => ⟨e n, On.compl (on n) (d n), On.compl (oa n) (d n)⟩)
  have c : ∀ᶠ n in hyperfilter ℕ, K.S.V.const (N n) := x.rational.over.mono fun n h => (Sys.over_sys.1 (e n ▸ h)).1
  have jets : ∀ᶠ n in hyperfilter ℕ, sys (J.source n) ((T.probe n).value (N n) (A n)) = T.jets X n := c.mono fun n c => by
    rw [MovingFatPoint.jets, ← e, Probe.jets_sys _ c (On.compl (on n) (d n)) (On.compl (oa n) (d n)), (eq n).1]
  refine ⟨J, _, fun n => (eq n).2.2, jets, fun C b => ?_, fun ε p => ?_⟩
  · have p := (div_pos ((Varieties.Growth.vol_nonneg (.cls _)).trans_lt l) T.small.weight_pos).trans b
    filter_upwards [x.rank.eventually_const_lt ((div_lt_one p).2 b), jets, unit, x.rational.over] with n r j u o
    rw [div_lt_div_iff₀ p (mul_pos (T.mass_pos n) o.pos), ← j, Sys.rank_sys] at r
    linarith
  · filter_upwards [near ε p, c] with n h c
    rwa [(eq n).1, inf_of_le_right (Probe.value_le _ c _)]

theorem slopes {C : ℝ} (l : T.vol X / O.weight B < C) : (K.scaled u).Rational (T.jets X) ∧ (∀ i, (K.scaled u).deg (T.jets X) i ≤ C * (K.S.cls (O.prod B.members)).1 i) ∧
    ∀ i, ∀ v > (K.S.cls (O.prod B.members)).1 i, (K.scaled u).lower (T.jets X) i v ≤ 0 := by
  obtain ⟨Λ, l, l'⟩ := exists_between ((div_lt_iff₀ T.small.weight_pos).1 l)
  obtain ⟨J, A, -, e, b, d⟩ := x.exists_near l
  have := J.slopes (O.fixed_prod _) ((e.and x.over_jets).mono fun _ h => (h.1 ▸ h.2 : (sys _ _).Over _ _)) (b C ((div_lt_iff₀ T.small.weight_pos).2 l')) d
  rw [← Varieties.deg_congr (𝓕 := K.scaled u) e, ← Varieties.lower_congr (𝓕 := K.scaled u) e]
  exact ⟨this.1.congr e, this.2⟩

theorem rational_jets : (K.scaled u).Rational (T.jets X) := (x.slopes (lt_add_one _)).1

end MovingFatPoint.Line
end RankTwoForms
