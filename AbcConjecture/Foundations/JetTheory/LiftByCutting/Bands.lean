module

public import AbcConjecture.Foundations.JetTheory.LiftByCutting.DigitBandSums

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.CutLift
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {η l : ℝ}

theorem cast_ne (h : Par p η l) {a b : ℕ} (ha : a < 7) (hb : b < 7) (hab : a ≠ b) : (a : ZMod p) ≠ b := fun e => by
  have := congrArg ZMod.val e
  rw [ZMod.val_cast_of_lt (ha.trans_le h.p7), ZMod.val_cast_of_lt (hb.trans_le h.p7)] at this
  exact hab this
theorem card_nodesZeroTwoThree (h : Par p η l) : (NodesZeroTwoThree p).card = 3 := by
  have h₁ : (0 : ZMod p) ≠ 2 := by exact_mod_cast cast_ne h (a := 0) (b := 2) (by omega) (by omega) (by omega)
  have h₂ : (0 : ZMod p) ≠ 3 := by exact_mod_cast cast_ne h (a := 0) (b := 3) (by omega) (by omega) (by omega)
  have h₃ : (2 : ZMod p) ≠ 3 := by exact_mod_cast cast_ne h (a := 2) (b := 3) (by omega) (by omega) (by omega)
  rw [NodesZeroTwoThree, Finset.card_map, Finset.card_eq_three]
  exact ⟨0, 2, 3, h₁, h₂, h₃, rfl⟩
theorem six_notMem (h : Par p η l) : ((6 : ZMod p) : OnePoint (ZMod p)) ∉ NodesZeroTwoThree p := by
  have h₁ : (6 : ZMod p) ≠ 0 := by exact_mod_cast cast_ne h (a := 6) (b := 0) (by omega) (by omega) (by omega)
  have h₂ : (6 : ZMod p) ≠ 2 := by exact_mod_cast cast_ne h (a := 6) (b := 2) (by omega) (by omega) (by omega)
  have h₃ : (6 : ZMod p) ≠ 3 := by exact_mod_cast cast_ne h (a := 6) (b := 3) (by omega) (by omega) (by omega)
  simp [NodesZeroTwoThree, h₁, h₂, h₃]
theorem four_ne (h : Par p η l) : (4 : ZMod p) ≠ 0 := by
  exact_mod_cast cast_ne h (a := 4) (b := 0) (by omega) (by omega) (by omega)
theorem indep_single {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![(Finsupp.single a 1 : Vec p), Finsupp.single b 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  exact ⟨by simpa [h, h.symm] using DFunLike.congr_fun e a, by simpa [h, h.symm] using DFunLike.congr_fun e b⟩

def three (p : ℕ) (l : ℝ) : ℝ≥0 := ((NodesZeroTwoThree p).card : ℝ≥0) * l.toNNReal
omit [Fact p.Prime] in
theorem coe_theta (h : Par p η l) : (theta η l : ℝ) = l * (2 - η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.l2]) (by linarith [h.η4]))
omit [Fact p.Prime] in
theorem coe_windowUpperEndNNReal (h : Par p η l) : (WindowUpperEndNNReal η l : ℝ) = l * (1 + η / 2) :=
  Real.coe_toNNReal _ (mul_nonneg (by linarith [h.l2]) (by linarith [h.η0]))
theorem three_eq (h : Par p η l) : three p l = WindowUpperEndNNReal η l + theta η l := by
  refine NNReal.eq ?_
  rw [three, card_nodesZeroTwoThree h, NNReal.coe_add, coe_theta h, coe_windowUpperEndNNReal h, NNReal.coe_mul,
    Real.coe_toNNReal _ (by linarith [h.l2])]
  push_cast
  ring

structure CurveProfiles (p : ℕ) [Fact p.Prime] (η l : ℝ) (γp γm : ℝ → ℝ≥0) : Prop where
  hp : IsBoundedBorelProfile p γp
  hm : IsBoundedBorelProfile p γm
  val : ∀ μ ∈ Set.Ico (1 : ℝ) p, γm μ ≤ theta η l ∧ γp μ - theta η l = psi η l μ
  curve : ∀ (M : FiniteLengthSystem.{0} (Kb p)) (B : Bands p M) (d d' : Vec p), LinearIndependent (ZMod p) ![d, d'] →
    ∀ S : Set ℝ, MeasurableSet S →
      hR p (NodesZeroTwoThree p) (fun v => B.F (S.indicator fun _ => l.toNNReal) (planeLine₂ p d d' v)) (6 : ZMod p) =
        B.F (S.indicator γp) (planeLine₂ p d d' (6 : ZMod p)) ⊞₂ B.F (S.indicator γm) (planeLine₂ p d d' (2 : ZMod p))
theorem exists_curveProfiles (h : Par p η l) : ∃ γp γm, CurveProfiles p η l γp γm :=
  let ⟨γp, γm, hp, hm, val, curve⟩ := curve_six_profiles h
  ⟨γp, γm, hp, hm, fun μ hμ => ⟨(val μ hμ).1, (val μ hμ).2.1⟩, curve⟩

theorem indicator_mul_windowIndicator (S : Set ℝ) (γ : ℝ → ℝ≥0) :
    S.indicator γ * windowIndicator η l = (S ∩ win η l).indicator γ ∧
      S.indicator γ * (1 - windowIndicator η l) = (S \ win η l).indicator γ := by
  constructor <;> funext μ <;> by_cases h₁ : μ ∈ S <;> by_cases h₂ : μ ∈ win η l <;> simp [windowIndicator, h₁, h₂]

variable {γp γm : ℝ → ℝ≥0} {S : Set ℝ}
theorem CurveProfiles.mul_psi (hb : CurveProfiles p η l γp γm) (h : Par p η l) (hA : win η l ⊆ S) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (S.indicator γp μ * psi η l μ : ℝ) = psi η l μ * psi η l μ + theta η l * psi η l μ := by
  rcases (zero_le (a := psi η l μ)).eq_or_lt with z | pos
  · simp [← z]
  · have v := (hb.val μ hμ).2
    have le : theta η l ≤ γp μ := (tsub_pos_iff_lt.1 (v ▸ pos)).le
    rw [Set.indicator_of_mem (hA ((h.psi_le μ).2.1 pos)), ← add_mul, ← NNReal.coe_add, ← tsub_add_cancel_of_le le, v]

variable [W.IsDense] (D : Digits W)
theorem CurveProfiles.curve_six_eq_band_box_band (hb : CurveProfiles p η l γp γm) (hS : MeasurableSet S) {e e' : NameSampleSpace → ZMod p} (he : Unif (pair e e')) :
    hR p (NodesZeroTwoThree p) (fun v => D.band (S.indicator fun _ => l.toNNReal) (planeLine e e' v)) (6 : ZMod p) =
      D.band (S.indicator γp) (fun ω => 1 * e ω + 6 * e' ω) ⊞₂ D.band (S.indicator γm) fun ω => 1 * e ω + 2 * e' ω := by
  obtain ⟨Z, -, i⟩ := exists_indep Unit (unif_vec he).1
  obtain ⟨B, hB, -⟩ := (unif_vec he).exists_blk i.symm
  obtain ⟨B', -, link, -⟩ := D.exists_bands_at (unif_vec he) hB
  have line : ∀ γ, IsBoundedBorelProfile p γ → ∀ v,
      B'.F γ (planeLine₂ p (Finsupp.single 0 1) (Finsupp.single 1 1) v) = D.band γ (planeLine e e' v) := fun γ hγ v => by
    cases v with
    | infty =>
      refine (link γ (Finsupp.single 1 1) hγ (by simp) (Finsupp.support_single_subset.trans (by simp))).trans ?_
      simp [planeLine]
    | coe s =>
      refine (link γ (Finsupp.single 0 1 + s • Finsupp.single 1 1) hγ (fun e => by simpa using DFunLike.congr_fun e 0)
        (Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_single_subset.trans (by simp))
          (Finsupp.support_smul.trans (Finsupp.support_single_subset.trans (by simp)))))).trans ?_
      simp [planeLine]
  have := hb.curve _ B' _ _ (indep_single zero_ne_one) S hS
  simp only [line _ ((IsBoundedBorelProfile.const _).indicator hS), line _ (hb.hp.indicator hS), line _ (hb.hm.indicator hS)] at this
  simpa [planeLine] using this

end AbcFoundations.JetTheory.CutLift
