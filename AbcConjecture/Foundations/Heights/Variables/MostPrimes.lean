module

public import AbcConjecture.Foundations.Heights.Variables.Basic
import AbcConjecture.Foundations.HadamardValuedLattices.RealUltralimit
import AbcConjecture.Foundations.JetTheory.Lifts.PrimeCounting.PrimesInInterval
import AbcConjecture.Foundations.Heights.MostPrimes.Counting

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

namespace Regime
variable (R : Regime)

theorem card_window_ge : ∀ᶠ i in atTop, R.J i ^ 9 / 100 ≤ (R.win i).card := by
  filter_upwards [R.hJ.eventually_ge_atTop (361 ^ 2)] with i hi
  have hJ : 1 ≤ R.J i := le_trans (by norm_num) hi
  have hx : 1 ≤ R.J i ^ 10 := one_le_pow₀ hJ
  have hn : (1 : ℝ) ≤ ⌊R.J i ^ 10⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hx)
  have hlt := Nat.lt_floor_add_one (R.J i ^ 10)
  have hle := Nat.floor_le (zero_le_one.trans hx)
  have hsub : JetTheory.Scale.bertrandPrimes ⌊R.J i ^ 10⌋₊ ⊆ R.win i := by
    intro P hP
    obtain ⟨hP, hprime⟩ := Finset.mem_filter.1 hP
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hP
    refine Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans ?_), Nat.le_floor ?_⟩, hprime⟩
    · exact_mod_cast h1
    · have h2' : (P : ℝ) ≤ 2 * ⌊R.J i ^ 10⌋₊ := by exact_mod_cast h2
      linarith
  have hcard : R.J i ^ 9 ≤ (R.win i).card :=
    (JetTheory.Scale.pow_nine_le_card hi (by linarith)).trans (Nat.cast_le.2 (Finset.card_le_card hsub))
  linarith [one_le_pow₀ (n := 9) hJ]

private theorem eventually_one_le_and_card_window_ge : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ R.J i ^ 9 / 100 ≤ (R.win i).card :=
  (tendsto_J.eventually_ge_atTop 1).and (R.card_window_ge.filter_mono R.hU)

private theorem card_window_pos : ∀ᶠ i in (R.U : Filter ℕ), (0 : ℝ) < (R.win i).card := by
  filter_upwards [R.eventually_one_le_and_card_window_ge] with i hi
  linarith [one_le_pow₀ (n := 9) hi.1, hi.2]

private theorem prime_of_mem_window {i P : ℕ} (h : P ∈ R.win i) : P.Prime := (Finset.mem_filter.1 h).2

private theorem mem_most {A : Set (ℕ × ℕ)} : A ∈ R.most ↔ Tendsto (R.share A) (R.U : Filter ℕ) (𝓝 0) := Iff.rfl

open Classical in
private noncomputable def miss (A : Set (ℕ × ℕ)) (i : ℕ) : Finset ℕ := (R.win i).filter fun P => (i, P) ∉ A

private theorem mem_miss {A : Set (ℕ × ℕ)} {i P : ℕ} : P ∈ R.miss A i ↔ P ∈ R.win i ∧ (i, P) ∉ A := by
  simp [miss]

private theorem share_eq (A : Set (ℕ × ℕ)) (i : ℕ) : R.share A i = ((R.miss A i).card : ℝ) / (R.win i).card := by
  rw [share, ← Set.ncard_coe_finset (R.miss A i)]
  simp only [← R.mem_miss, Finset.setOfPred_mem]

private theorem share_nonneg (A : Set (ℕ × ℕ)) (i : ℕ) : 0 ≤ R.share A i := by
  unfold share
  positivity

private theorem mem_most_of_window {A : Set (ℕ × ℕ)} (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ R.win i, (i, P) ∈ A) :
    A ∈ R.most := by
  refine R.mem_most.2 (tendsto_const_nhds.congr' (h.mono fun i hi => ?_))
  have hmiss : R.miss A i = ∅ :=
    Finset.eq_empty_of_forall_notMem fun P hP => (R.mem_miss.1 hP).2 (hi P (R.mem_miss.1 hP).1)
  simp [share_eq, hmiss]

instance : R.most.NeBot := by
  refine ⟨fun hbot => ?_⟩
  have h0 : Tendsto (R.share ∅) (R.U : Filter ℕ) (𝓝 0) := R.mem_most.1 (by rw [hbot]; exact mem_bot)
  have h1 : Tendsto (R.share ∅) (R.U : Filter ℕ) (𝓝 1) := by
    refine tendsto_const_nhds.congr' (R.card_window_pos.mono fun i hi => ?_)
    have hmiss : R.miss ∅ i = R.win i := Finset.ext fun P => by simp [mem_miss]
    rw [share_eq, hmiss, div_self hi.ne']
  exact zero_ne_one (tendsto_nhds_unique h0 h1)

instance : R.mostP.NeBot := by
  refine comap_neBot fun A hA => ?_
  have hprime : {p : ℕ × ℕ | p.2.Prime} ∈ R.most :=
    R.mem_most_of_window (Eventually.of_forall fun _ _ hP => R.prime_of_mem_window hP)
  obtain ⟨p, hpA, hp⟩ := nonempty_of_mem (inter_mem hA hprime)
  exact ⟨(p.1, ⟨p.2, hp⟩), hpA⟩

theorem most_fst : Tendsto Prod.fst R.most (R.U : Filter ℕ) := fun _ hS =>
  R.mem_most_of_window (mem_of_superset hS fun _ hi _ _ => hi)

theorem tendsto_fst_mostPrimes : Tendsto Prod.fst R.mostP (R.U : Filter ℕ) := R.most_fst.comp tendsto_comap

theorem most_mem_window : ∀ᶠ p in R.most, p.2 ∈ R.win p.1 := R.mem_most_of_window (Eventually.of_forall fun _ _ hP => hP)

theorem prime_and_bounds_of_mem_window {i P : ℕ} (h : P ∈ R.win i) (hJ : 1 ≤ R.J i) :
    P.Prime ∧ R.J i ^ 10 ≤ P ∧ (P : ℝ) ≤ 2 * R.J i ^ 10 ∧ P ≤ 2 * R.P₀ i := by
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 h).1
  have hup : (P : ℝ) ≤ 2 * R.J i ^ 10 := (Nat.le_floor_iff (by positivity)).1 h2
  refine ⟨R.prime_of_mem_window h, Nat.ceil_le.1 h1, hup, ?_⟩
  have : (P : ℝ) ≤ 2 * R.P₀ i := hup.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) zero_le_two)
  exact_mod_cast this

theorem eventually_mostPrimes₂ {q : ℕ × Nat.Primes → Prop} :
    (∀ᶠ p in R.mostP, q p) ↔ ∀ᶠ p in R.most, ∀ h : p.2.Prime, q (p.1, ⟨p.2, h⟩) := by
  rw [mostP, eventually_comap]
  refine eventually_congr (Eventually.of_forall fun p => ⟨fun H h => H _ rfl, ?_⟩)
  rintro H a rfl
  exact H a.2.2

theorem most_of_bad (bad : ℕ → Finset ℕ) (δ : ℕ → ℝ) (hδ : Tendsto δ (R.U : Filter ℕ) (𝓝 0))
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((bad i).card : ℝ) ≤ δ i * (R.win i).card) :
    ∀ᶠ p in R.most, p.2 ∉ bad p.1 := by
  refine R.mem_most.2 (squeeze_zero' (Eventually.of_forall (R.share_nonneg _)) ?_ hδ)
  filter_upwards [h, R.card_window_pos] with i hi hpos
  rw [share_eq, div_le_iff₀ hpos]
  refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun P hP => ?_)) hi
  exact not_not.1 (R.mem_miss.1 hP).2

private theorem most_notMem_of_card_le (bad : ℕ → Finset ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ((bad i).card : ℝ) ≤ C * R.J i ^ 8) : ∀ᶠ p in R.most, p.2 ∉ bad p.1 := by
  refine R.most_of_bad bad (fun i => 100 * C / R.J i) (tendsto_const_nhds.div_atTop tendsto_J) ?_
  filter_upwards [h, R.eventually_one_le_and_card_window_ge] with i hi hwin
  have hJ : 0 < R.J i := zero_lt_one.trans_le hwin.1
  calc ((bad i).card : ℝ) ≤ C * R.J i ^ 8 := hi
    _ = 100 * C / R.J i * (R.J i ^ 9 / 100) := by field_simp
    _ ≤ 100 * C / R.J i * (R.win i).card := mul_le_mul_of_nonneg_left hwin.2 (by positivity)

theorem most_diag (A : ℕ → Set (ℕ × ℕ)) (hA : ∀ m, A m ∈ R.most) :
    ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.win i) ∧ {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.most ∧
      ∀ m, ∀ᶠ i in (R.U : Filter ℕ), ∀ P ∈ 𝒢 i, (i, P) ∈ A m := by
  classical
  let B : ℕ → Set (ℕ × ℕ) := fun n => ⋂ m ∈ Set.Iic n, A m
  have hB : ∀ n, B n ∈ R.most := fun n => (biInter_mem (Set.finite_Iic n)).2 fun m _ => hA m
  obtain ⟨m, hm, hshare⟩ := exists_diag R.U R.hU (fun n i => R.share (B n) i ≤ 1 / ((n : ℝ) + 1))
    fun n => (R.mem_most.1 (hB n)).eventually_le_const Nat.one_div_pos_of_nat
  refine ⟨fun i => (R.win i).filter fun P => (i, P) ∈ B (m i), fun i => Finset.filter_subset _ _, ?_, fun n => ?_⟩
  · refine R.mem_most.2 (squeeze_zero' (Eventually.of_forall (R.share_nonneg _)) ?_
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm))
    filter_upwards [hshare] with i hi
    refine le_trans (le_of_eq ?_) (hi (m i) le_rfl)
    rw [share_eq, share_eq]
    congr 3
    ext P
    simp +contextual [mem_miss]
  · filter_upwards [hm.eventually_ge_atTop n] with i hi P hP
    exact Set.mem_iInter₂.1 (Finset.mem_filter.1 hP).2 n hi

theorem most_of_sum (f : ℕ → ℕ → ℝ) (h0 : ∀ i P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.win i, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.most, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  have hfew := R.most_notMem_of_card_le (fun i => (R.win i).filter fun P => 1 / R.J i ^ 2 < f i P) zero_le_two (by
    filter_upwards [h, R.eventually_one_le_and_card_window_ge] with i hi hwin
    have hJ : 0 < R.J i := zero_lt_one.trans_le hwin.1
    refine (MostPrimes.card_large_le _ (fun _ => R.prime_of_mem_window) _ (fun P _ => h0 i P) (by positivity) hi).trans ?_
    calc 2 * R.J i ^ 4 / (1 / R.J i ^ 2) = 2 * R.J i ^ 6 := by field_simp
      _ ≤ 2 * R.J i ^ 8 := by gcongr; exacts [hwin.1, by norm_num])
  filter_upwards [hfew, R.most_mem_window] with p hp hwin
  exact not_lt.1 fun hlt => hp (Finset.mem_filter.2 ⟨hwin, hlt⟩)

theorem most_not_dvd (u : IntegerSeq) (hu : R.Exp u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.most, ¬ (p.2 : ℤ) ∣ u p.1 := by
  obtain ⟨C, hC⟩ := hu
  have hfew := R.most_notMem_of_card_le (fun i => (u i).natAbs.primeFactors) (C := 2 * |C|) (by positivity) (by
    filter_upwards [hC, h0, R.eventually_one_le_and_card_window_ge] with i hi hne hwin
    refine (MostPrimes.card_primeFactors_le hne hi).trans ?_
    have hJ : R.J i ≤ R.J i ^ 8 := le_self_pow₀ hwin.1 (by norm_num)
    linarith [mul_le_mul (le_abs_self C) hJ (zero_le_one.trans hwin.1) (abs_nonneg C)])
  filter_upwards [hfew, R.most_mem_window, R.most_fst.eventually h0] with p hp hwin hne hdvd
  exact hp (Nat.mem_primeFactors.2 ⟨R.prime_of_mem_window hwin, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 hne⟩)

theorem mostPrimes_le_of_sum_le (f : ℕ → Nat.Primes → ℝ) (h0 : ∀ᶠ i in (R.U : Filter ℕ), ∀ P, 0 ≤ f i P)
    (h : ∀ᶠ i in (R.U : Filter ℕ), ∀ s : Finset Nat.Primes, ∑ P ∈ s, f i P * Real.log P ≤ R.J i ^ 4) :
    ∀ᶠ p in R.mostP, f p.1 p.2 ≤ 1 / R.J p.1 ^ 2 := by
  let g : ℕ → ℕ → ℝ := fun i P => if hP : P.Prime then max (f i ⟨P, hP⟩) 0 else 0
  have hg0 : ∀ i P, 0 ≤ g i P := fun i P => by
    simp only [g]
    split_ifs
    exacts [le_max_right _ _, le_rfl]
  have hsum : ∀ᶠ i in (R.U : Filter ℕ), ∑ P ∈ R.win i, g i P * Real.log P ≤ R.J i ^ 4 := by
    filter_upwards [h0, h] with i hi0 hi
    refine le_trans (le_of_eq ?_) (hi ((R.win i).subtype Nat.Prime))
    rw [← Finset.sum_subtype_of_mem (fun P => g i P * Real.log P) fun _ => R.prime_of_mem_window]
    refine Finset.sum_congr rfl fun P _ => ?_
    simp only [g, dite_eq_left P.2]
    rw [max_eq_left (hi0 P)]
  refine R.eventually_mostPrimes₂.2 ((R.most_of_sum g hg0 hsum).mono fun p hp hP => le_trans ?_ hp)
  simp only [g, dite_eq_left hP]
  exact le_max_left _ _

theorem mostPrimes_not_dvd (u : IntegerSeq) (hu : R.Exp u) (h0 : ∀ᶠ i in (R.U : Filter ℕ), u i ≠ 0) :
    ∀ᶠ p in R.mostP, ¬ ((p.2 : ℕ) : ℤ) ∣ u p.1 :=
  R.eventually_mostPrimes₂.2 ((R.most_not_dvd u hu h0).mono fun _ hp _ => hp)

end Regime

end AbcFoundations.Heights
