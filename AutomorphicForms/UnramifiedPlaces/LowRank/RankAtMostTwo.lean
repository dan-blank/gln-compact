import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.RepresentedSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate Pointwise

namespace UnramifiedPlaces.Rank
open GeneralLinearForms GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Descent
open GeneralLinearForms.Descent.Part (bt ta)
open GeneralLinearForms.ProductsFromTransfers (tn)

variable {K : Type} [Field K] [NumberField K]

theorem tensor_finset_sum₃ {ι : Type} (s : Finset ι) (a : Multiset ℂ) (b : ι → Multiset ℂ) : ten a (∑ i ∈ s, b i) = ∑ i ∈ s, ten a (b i) := by
  induction s using Finset.induction_on with
  | empty => simp [ten]
  | insert i s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, ← ih]; simp [ten, Multiset.bind_add]

theorem card_tensor₄ (a b : Multiset ℂ) : (ten a b).card = a.card * b.card := by
  simp [ten, Multiset.card_bind, Function.comp_def]

theorem tr_mul (α β : Sys K) (v : Pl K) : tr (tn α β) v = tr α v * tr β v := by
  have l (z : ℂ) : ((β v).map fun y => z * y).sum = z * (β v).sum :=
    (Multiset.sum_map_mul_left (s := β v) (a := z) (f := fun y => y)).trans (by rw [Multiset.map_id'])
  have r : ((α v).map fun z => z * (β v).sum).sum = (α v).sum * (β v).sum :=
    (Multiset.sum_map_mul_right (s := α v) (a := (β v).sum) (f := fun y => y)).trans (by rw [Multiset.map_id'])
  refine Eq.trans ?_ r
  rw [tr, tn, ten, Multiset.sum_bind]
  exact congrArg _ (Multiset.map_congr rfl fun z _ => l z)

theorem norm_sum_le_card {a : Multiset ℂ} (h : ∀ z ∈ a, ‖z‖ = 1) : ‖a.sum‖ ≤ a.card := by
  have e : a.map (fun x => ‖x‖) = a.map fun _ => (1 : ℝ) := Multiset.map_congr rfl h
  have l : ‖a.sum‖ ≤ (a.map fun x => ‖x‖).sum := norm_multiset_sum_le a
  rw [e] at l
  simpa using l

theorem Cus_empty_ch_of_Chr {e : Pl K → ℂ} (he : Chr e) : IsUnimodularCuspidalOff ∅ (ch e) :=
  ⟨he, fun v _ z hz => by rw [Multiset.mem_singleton.1 hz]; exact (allFieldsUnramifiedCharacterRules_holds K).norm e he v⟩

theorem recip {α : Sys K} {γ : Sys ℚ} {c : ℂ} (ha : Bd (tr α)) (hg : Bd (tr (res K γ))) (h : HasMeanInnerProduct (tr (inductionToRat α)) (tr γ) c) :
    HasMeanInnerProduct (tr α) (tr (res K γ)) c := by
  choose T _ hT using (degs K).fib
  refine (hasDirichletMean_degreeOnePlaceSum_iff hT (degs K) (Pair.bounded_mul_conj ha hg) c).1 ?_
  rw [degreeOnePlaceSum_projection_formula hT, ← trace_inductionToRat hT]
  exact h

theorem inner_le_mul_inner_of_eventually {φ φ' ψ : Pl K → ℂ} {a b C : ℕ} (bφ : Bd φ) (bφ' : Bd φ') (bψ : Bd ψ) (h : HasMeanInnerProduct φ φ' a) (h' : HasMeanInnerProduct ψ ψ b)
    (e : ∀ᶠ v in cofinite, ∃ t : ℝ, t ≤ C ∧ φ v * conj (φ' v) = t * (ψ v * conj (ψ v))) : a ≤ C * b := by
  have ev : ∀ᶠ v in cofinite, (φ v * conj (φ' v)).re ≤ ((C : ℂ) * (ψ v * conj (ψ v))).re := e.mono fun v ⟨t, ht, hv⟩ => by
    rw [hv, mul_conj, ← ofReal_natCast, ← ofReal_mul, ← ofReal_mul, ofReal_re, ofReal_re]
    exact mul_le_mul_of_nonneg_right ht (normSq_nonneg _)
  have l := (auxiliary_assembly_step_holds K).le _ (fun v => (C : ℂ) * (ψ v * conj (ψ v))) _ _ (Pair.bounded_mul_conj bφ bφ') (Pair.bd_smul (C : ℂ) (Pair.bounded_mul_conj bψ bψ)) ev h ((auxiliary_assembly_step_holds K).mul _ _ _ h')
  rw [← Nat.cast_mul, natCast_re, natCast_re] at l
  exact_mod_cast l

theorem weaklyAutomorphic_tensor_of_cuspidal (fl : AllRanksTemperedAE K) (pr : ∀ S : Finset (Pl K), ProductsExactOff S) {S : Finset (Pl K)} {c s : Sys K} (hc : IsUnimodularCuspidalOff S c) (ws : IsWeaklyAutomorphic s) : IsWeaklyAutomorphic (tn c s) := by
  obtain ⟨T, r, b, hb, e⟩ := ws.fam
  have w : ∀ i, IsWeaklyAutomorphic (tn c (b i)) := fun i => by
    obtain ⟨⟨f, hf⟩, h1⟩ : IsUnimodularCuspidalOff (S ∪ T) c := hc.mono Finset.subset_union_left
    obtain ⟨⟨g, hg⟩, h2⟩ : IsUnimodularCuspidalOff (S ∪ T) (b i) := (hb i).mono Finset.subset_union_right
    obtain ⟨Y, hY⟩ := pr _ f g _ _ hf hg
    refine (was K).ofI fl Y _ ((ev_notMem _).mono hY) (((degs K).inf.and_eventually (ev_notMem (S ∪ T))).mono fun v hv z hz => ?_)
    obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, h1 v hv.2 x hx, h2 v hv.2 y hy, one_mul]
  refine (IsWeaklyAutomorphic.sum Finset.univ _ fun i _ => w i).congr ((ev_notMem T).mono fun v hv => ?_)
  simp only [Finset.sum_apply, tn, e v hv, tensor_finset_sum₃]

section
variable {T : Finset (Pl K)} {r : ℕ} {d : Fin r → Sys K} {p : Sys K} (hd : ∀ i, IsUnimodularCuspidalOff T (d i)) (e : ∀ v ∉ T, p v = ∑ i, d i v)
include hd e

theorem member (i : Fin r) : ∃ n : ℕ, HasMeanInnerProduct (tr p) (tr (d i)) (1 + n) := by
  have w := IsWeaklyAutomorphic.sum (Finset.univ.erase i) d fun j _ => (hd j).wa
  have e' : p =ᶠ[cofinite] d i + ∑ j ∈ Finset.univ.erase i, d j := (ev_notMem T).mono fun v hv => by
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), e v hv, Finset.sum_apply]
  obtain ⟨n, hn⟩ := (waP K _ _ w (hd i).wa).1
  have b := bt (hd i).wa
  exact ⟨n, Pair.congr (auxiliary_assembly_step_holds K) (Pair.bd_add b (bt w)) b (ta e').symm .rfl (Pair.add_l (auxiliary_assembly_step_holds K) b (bt w) b ((was K).cuspCondition₂ T _ (hd i)).2 hn)⟩

theorem count (wp : IsWeaklyAutomorphic p) {a : ℕ} (ha : HasMeanInnerProduct (tr p) (tr p) a) : r ≤ a := by
  choose n hn using member hd e
  have h := Pair.sum_r (auxiliary_assembly_step_holds K) Finset.univ (fun i => tr (d i)) (fun i => 1 + (n i : ℂ)) (bt wp) fun i _ => ⟨bt (hd i).wa, hn i⟩
  have et : tr p =ᶠ[cofinite] ∑ i, tr (d i) := (ev_notMem T).mono fun v hv => by
    rw [← match_tr_sum, tr, tr, e v hv, Finset.sum_apply]
  have u := Pair.unique (Pair.congr (auxiliary_assembly_step_holds K) (bt wp) (bt wp) .rfl et ha) h
  have u' : a = ∑ i, (1 + n i) := by exact_mod_cast u
  rw [u', Finset.sum_add_distrib]
  simp
end

theorem exists_high {S T : Finset (Pl K)} {c s : Sys K} {f : Form K} {m N r : ℕ} {d : Fin r → Sys K} {g : Fin r → Form K} (hc : IsUnimodularCuspidalOff S c) (hf : Par f S c)
    (h3 : f.n < 3) (ws : IsWeaklyAutomorphic s) (hs : HasMeanInnerProduct (tr s) (tr s) N) (hm : ∀ᶠ v in cofinite, (s v).card = m) (lt : 4 * N < m) (wp : IsWeaklyAutomorphic (tn c s))
    (hd : ∀ i, IsUnimodularCuspidalOff T (d i)) (e : ∀ v ∉ T, tn c s v = ∑ i, d i v) (hg : ∀ i, Par (g i) T (d i)) : ∃ i, 3 ≤ (g i).n := by
  by_contra! h
  obtain ⟨a, ha⟩ := (waP K _ _ wp wp).1
  have h1 := count hd e wp ha
  have h2 : a ≤ f.n ^ 2 * N := inner_le_mul_inner_of_eventually (bt wp) (bt wp) (bt ws) ha hs ((ev_notMem S).mono fun v hv => by
    have l := norm_sum_le_card (hc.2 v hv)
    rw [(hf v hv).1] at l
    refine ⟨‖tr c v‖ ^ 2, ?_, ?_⟩
    · rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) l 2
    · rw [tr_mul, map_mul, ofReal_pow, ← mul_conj']
      ring)
  obtain ⟨v, -, v1, v2, v3⟩ := ((degs K).inf.and_eventually ((ev_notMem S).and ((ev_notMem T).and hm))).exists
  have k := congrArg Multiset.card (e v v2)
  rw [tn, card_tensor₄, (hf v v1).1, v3, Multiset.card_sum] at k
  have k' : ∑ i, (d i v).card ≤ r * 2 := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => (d i v).card) 2 fun i _ => (hg i v v2).1.trans_le (Nat.le_of_lt_succ (h i))
  have p := f.pos
  rw [← k] at k'
  obtain q | q : f.n = 1 ∨ f.n = 2 := by omega
  all_goals rw [q] at k' h2; omega

end UnramifiedPlaces.Rank
