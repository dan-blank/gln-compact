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

end Regime

end AbcFoundations.Heights
