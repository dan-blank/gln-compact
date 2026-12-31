import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.ParahoricLevels
import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Purity
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalDescent
section

open Finset
namespace AutomorphyLifting.Y.GaleRyserZeroOneMatrices
section
variable {ρ κ : Type} [Fintype ρ] [DecidableEq κ]

def colS (M : ρ → Finset κ) (i : κ) : ℕ := (univ.filter fun j => i ∈ M j).card

lemma col_sum (M : ρ → Finset κ) (i : κ) : colS M i = ∑ j, if i ∈ M j then 1 else 0 := card_filter _ _

lemma dbl_count (M : ρ → Finset κ) (I : Finset κ) : ∑ i ∈ I, colS M i = ∑ j, (I ∩ M j).card := by
  simp only [col_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_filter, filter_mem_eq_inter]

lemma sum_columnSum_le_sum_min (M : ρ → Finset κ) (I : Finset κ) : ∑ i ∈ I, colS M i ≤ ∑ j, min (M j).card I.card := by
  rw [dbl_count]
  exact sum_le_sum fun j _ => le_min (card_le_card inter_subset_right) (card_le_card inter_subset_left)

lemma sum_columnSum_eq_sum_card [Fintype κ] (M : ρ → Finset κ) : ∑ i, colS M i = ∑ j, (M j).card := by
  rw [dbl_count]; simp

lemma move_one (M : ρ → Finset κ) {i k : κ} (h : colS M k < colS M i) : ∃ M' : ρ → Finset κ,
    (∀ j, (M' j).card = (M j).card) ∧
    ∀ a, colS M' a + (if a = i then 1 else 0) = colS M a + (if a = k then 1 else 0) := by
  classical
  obtain ⟨j, hi, hk⟩ : ∃ j, i ∈ M j ∧ k ∉ M j := by
    by_contra hn
    push Not at hn
    exact absurd (card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, hn j (mem_filter.1 hj).2⟩) (not_le.2 h)
  have ne : i ≠ k := fun e => hk (e ▸ hi)
  refine ⟨Function.update M j (insert k ((M j).erase i)), fun j' => ?_, fun a => ?_⟩
  · by_cases e : j' = j
    · subst e
      rw [Function.update_self, card_insert_of_notMem (fun m => hk (mem_of_mem_erase m)), card_erase_add_one hi]
    · rw [Function.update_of_ne e]
  · rw [col_sum, col_sum, ← add_sum_erase _ _ (mem_univ j), ← add_sum_erase univ (fun j => if a ∈ M j then 1 else 0) (mem_univ j),
      Function.update_self, sum_congr rfl fun j' hj' => by rw [Function.update_of_ne (ne_of_mem_erase hj')]]
    by_cases e1 : a = i
    · subst e1; simp [hi, ne]; omega
    · by_cases e2 : a = k
      · subst e2; simp [hk, e1]; omega
      · simp [e1, e2]
end

lemma gr_anti {ρ : Type} [Fintype ρ] {s : ℕ} (l : ρ → ℕ) (b : Fin s → ℕ) (an : Antitone b) (e : ∑ i, b i = ∑ j, l j)
    (h : ∀ I : Finset (Fin s), ∑ i ∈ I, b i ≤ ∑ j, min (l j) I.card) :
    ∃ M : ρ → Finset (Fin s), (∀ j, (M j).card = l j) ∧ ∀ i, colS M i = b i := by
  classical
  let pre : ℕ → Finset (Fin s) := fun t => univ.filter fun i => i.val < t
  have cp : ∀ t, (pre t).card = min s t := fun t => Fin.card_filter_val_lt
  have ls : ∀ j, l j ≤ s := by
    have h1 := h univ
    rw [e, card_fin] at h1
    have h2 := (sum_eq_sum_iff_of_le (s := univ) (f := fun j => min (l j) s) (g := l) fun j _ => min_le_left _ _).1
      (le_antisymm (sum_le_sum fun j _ => min_le_left _ _) h1)
    intro j
    have := h2 j (mem_univ _)
    omega
  obtain ⟨M, ⟨m1, m2⟩, mx⟩ := Set.exists_max_image
    {M : ρ → Finset (Fin s) | (∀ j, (M j).card = l j) ∧ ∀ t, ∑ i ∈ pre t, b i ≤ ∑ i ∈ pre t, colS M i}
    (fun M => ∑ i : Fin s, i.val * colS M i) (Set.toFinite _) ⟨fun j => pre (l j), fun j => by
      have := ls j
      rw [cp]; omega, fun t => (h _).trans (le_of_eq (by
        rw [dbl_count]
        refine sum_congr rfl fun j _ => ?_
        have : pre t ∩ pre (l j) = pre (min t (l j)) := by ext; simp [pre]
        have := ls j
        simp only [*]
        omega))⟩
  refine ⟨M, m1, ?_⟩
  have tot : ∑ i, b i = ∑ i, colS M i := by rw [sum_columnSum_eq_sum_card, e]; exact sum_congr rfl fun j _ => (m1 j).symm
  by_cases hb : ∀ k, b k ≤ colS M k
  · exact fun i => ((sum_eq_sum_iff_of_le fun k _ => hb k).1 tot i (mem_univ _)).symm
  exfalso
  push Not at hb
  obtain ⟨k, hk, mn⟩ := exists_min_image (univ.filter fun k => colS M k < b k) id
    (hb.imp fun k hk => mem_filter.2 ⟨mem_univ _, hk⟩)
  replace hk := (mem_filter.1 hk).2
  have lo : ∀ a, a < k → b a ≤ colS M a := fun a ha => not_lt.1 fun q =>
    absurd (mn a (mem_filter.2 ⟨mem_univ _, q⟩)) (not_le.2 ha)
  obtain ⟨i, ik, hi⟩ : ∃ i, i < k ∧ b i < colS M i := by
    by_contra hn
    push Not at hn
    refine absurd (m2 (k + 1)) (not_le.2 (sum_lt_sum (fun a ha => ?_) ⟨k, by simp [pre], hk⟩))
    have : a ≤ k := by have := (mem_filter.1 ha).2; exact Fin.le_def.2 (by omega)
    rcases this.lt_or_eq with q | rfl
    exacts [hn a q, hk.le]
  have ik' : i.val < k.val := ik
  obtain ⟨M', n1, n2⟩ := move_one M (hk.trans_le ((an ik.le).trans hi.le))
  have key := mx M' ⟨fun j => (n1 j).trans (m1 j), fun t => ?_⟩
  · have := sum_congr rfl fun a (_ : a ∈ univ) => congrArg (a.val * ·) (n2 a)
    simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at this
    omega
  · have := sum_congr rfl fun a (_ : a ∈ pre t) => n2 a
    simp only [sum_add_distrib, sum_ite_eq'] at this
    have m := m2 t
    have mi : i ∈ pre t ↔ i.val < t := by simp [pre]
    have mk : k ∈ pre t ↔ k.val < t := by simp [pre]
    by_cases c1 : i.val < t
    · by_cases c2 : k.val < t
      · rw [if_pos (mi.2 c1), if_pos (mk.2 c2)] at this; omega
      · rw [if_pos (mi.2 c1), if_neg (mt mk.1 c2)] at this
        have : ∑ a ∈ pre t, b a < ∑ a ∈ pre t, colS M a := sum_lt_sum (fun a ha => lo a (by
          have := (mem_filter.1 ha).2
          exact Fin.lt_def.2 (by omega))) ⟨i, mi.2 c1, hi⟩
        omega
    · rw [if_neg (mt mi.1 c1)] at this; omega

theorem gale_ryser {ρ : Type} [Fintype ρ] {s : ℕ} (l : ρ → ℕ) (b : Fin s → ℕ) (e : ∑ i, b i = ∑ j, l j)
    (h : ∀ I : Finset (Fin s), ∑ i ∈ I, b i ≤ ∑ j, min (l j) I.card) :
    ∃ M : ρ → Finset (Fin s), (∀ j, (M j).card = l j) ∧ ∀ i, colS M i = b i := by
  let f : Fin s → ℕᵒᵈ := b
  let p := Tuple.sort f
  obtain ⟨M, m1, m2⟩ := gr_anti l (fun i => b (p i)) (fun x y q => Tuple.monotone_sort f q)
    ((Equiv.sum_comp p b).trans e) fun I => by
      have := h (I.map p.toEmbedding)
      rwa [sum_map, card_map] at this
  refine ⟨fun j => (M j).map p.toEmbedding, fun j => (card_map _).trans (m1 j), fun i => ?_⟩
  have := m2 (p.symm i)
  simp only [Equiv.apply_symm_apply] at this
  rw [← this]
  simp only [colS, mem_map_equiv]

end AutomorphyLifting.Y.GaleRyserZeroOneMatrices
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl Fixes)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass eulerPolynomial₂)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.Y.GaleRyserZeroOneMatrices
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
open AutomorphyLifting.X.HarrisStepWeightArithmetic (sz_card blocks_ex)
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

def Ineq {r s : ℕ} (l : Fin r → ℕ) (b : Fin s → ℕ) : Prop :=
  ∀ I : Finset (Fin s), ∑ i ∈ I, b i ≤ ∑ j, min (l j) I.card

lemma fixes_iwahori_of_parahoricFixed {π : Cusp K (Fin n)} {P : Ideal Zb} {s : ℕ} {b : Fin s → ℕ} (h : HasParahoricFixedVector π P b) (hP : P.IsMaximal) :
    Fixes (π.loc (pt K P hP).v) (AutomorphicRepresentationsGL.Iw _ n) :=
  let ⟨_, β, _, _, f⟩ := h
  kb.fixes_mono (kb.iwahori_le_parahoric₃ _ β) f

lemma ineq_of (hG : BaseChangeAndInduction.Glob) (hn : 0 < n) {π : Cusp K (Fin n)} {P : Ideal Zb} {s r : ℕ} {b : Fin s → ℕ}
    (h : HasParahoricFixedVector π P b) (hP : P.IsMaximal) {l : Fin r → ℕ} (sg : AutomorphicTensorProduct.HasUnlinkedSegmentLengths (π.loc (pt K P hP).v) l) :
    ∑ j, l j = n ∧ Ineq l b := by
  have fI := fixes_iwahori_of_parahoricFixed h hP
  obtain ⟨_, ⟨r', blk, mo, su⟩, hr, hsz, f⟩ := h
  simp only at hr
  subst hr
  set β : SymplecticTransfer.Blocks n := ⟨r', blk, mo, su⟩ with hβ
  obtain ⟨M, m1, m2⟩ := (AutomorphicTensorProduct.iwahori_segment_product_holds K _ n r _ l β hn (hG K n π _ hn).1 sg fI).1 f
  have m3 : ∀ i, colS M i = b i := fun i => by
    rw [← hsz i, ← m2 i]; simp only [colS]
  refine ⟨?_, fun I => ?_⟩
  · have := sum_columnSum_eq_sum_card M
    rw [Finset.sum_congr rfl fun j _ => m1 j, Finset.sum_congr rfl fun i _ => (m3 i).trans
      ((hsz i).symm.trans (sz_card β i))] at this
    rw [← this]
    exact AutomorphicComparison.sum_card β
  · have := sum_columnSum_le_sum_min M I
    rwa [Finset.sum_congr rfl fun i _ => m3 i, Finset.sum_congr rfl fun j _ => congrArg (min · I.card) (m1 j)] at this

lemma of_ineq (hG : BaseChangeAndInduction.Glob) (hn : 0 < n) {π : Cusp K (Fin n)} {P : Ideal Zb} {s r : ℕ} {b : Fin s → ℕ}
    (hP : P.IsMaximal) (fI : Fixes (π.loc (pt K P hP).v) (AutomorphicRepresentationsGL.Iw _ n)) {l : Fin r → ℕ}
    (sg : AutomorphicTensorProduct.HasUnlinkedSegmentLengths (π.loc (pt K P hP).v) l) (pos : ∀ j, 0 < b j) (sb : ∑ j, b j = n) (sl : ∑ j, l j = n)
    (q : Ineq l b) : HasParahoricFixedVector π P b := by
  obtain ⟨⟨r', blk, mo, su⟩, hr, hs⟩ := blocks_ex (n := n) b pos sb
  simp only at hr
  subst hr
  obtain ⟨M, m1, m2⟩ := gale_ryser l b (sb.trans sl.symm) q
  refine ⟨hP, ⟨r', blk, mo, su⟩, rfl, hs, (AutomorphicTensorProduct.iwahori_segment_product_holds K _ n r _ l _ hn (hG K n π _ hn).1 sg fI).2 ⟨M, m1, fun i => ?_⟩⟩
  rw [hs i, ← m2 i]; simp only [colS]

end AutomorphyLifting.Y.GaleRyserZeroOneMatrices
end
end
