import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Fintype.Card
import Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.FinitePlaceExponent
import Functoriality.SmallRank.AutomorphicForms.Temperedness.ArchimedeanSeparation
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.PoleAtOne
import Functoriality.SmallRank.AutomorphicForms.Temperedness.WeightZero
import Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.IsobaricSums
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.ModelStatement
import Functoriality.SmallRank.Statements.Ramanujan.InfinitePlaceBound
import Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArchimedeanExponents
import Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.TateFactorOrders
import Functoriality.SmallRank.Statements.Ramanujan.OneTemperedInfinitePlace
import Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
namespace CyclicBaseChange.MultisetPairingHall
variable {α β : Type*}
open Classical in
theorem countP_le_countP_of_imp (P Q : β → Prop) (X : Multiset β) (h : ∀ x ∈ X, P x → Q x) : X.countP P ≤ X.countP Q := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have i := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have ha := h a (Multiset.mem_cons_self a s)
    rw [Multiset.countP_cons, Multiset.countP_cons]
    split_ifs with c1 c2 c2
    · simpa using i
    · exact absurd (ha (by simpa using c1)) (by simpa using c2)
    · simp at c1 c2 ⊢
      omega
    · simpa using i
open Classical in
theorem countP_nsmul_eq_mul (P : α → Prop) (l : Multiset α) (n : ℕ) : (n • l).countP P = n * l.countP P := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, Multiset.countP_add, ih, Nat.succ_mul]
open Classical in
theorem countP_map_eq_countP_comp (P : α → Prop) (f : β → α) (X : Multiset β) : (X.map f).countP P = X.countP (fun x => P (f x)) := by
  rw [Multiset.countP_map, Multiset.countP_eq_card_filter]
open Classical in
theorem countP_eq_card_filter_univ (P : α → Prop) (l : Multiset α) : l.countP P = (Finset.univ.filter fun i : l => P i.1).card := by
  conv_lhs => rw [← Multiset.map_univ_coe l]
  rw [Multiset.countP_map]
  rfl
theorem hall (R : α → α → Prop) (l l' : Multiset α) (n : ℕ) (hn : 0 < n) (X : Multiset (α × α))
    (h1 : X.map Prod.fst = n • l) (h2 : X.map Prod.snd = n • l') (hR : ∀ p ∈ X, R p.1 p.2) :
    ∃ M : Multiset (α × α), M.map Prod.fst = l ∧ M.map Prod.snd = l' ∧ ∀ p ∈ M, R p.1 p.2 := by
  classical
  have cnt : ∀ P Q : α → Prop, (∀ x y, P x → R x y → Q y) → l.countP P ≤ l'.countP Q := by
    intro P Q h
    have a := countP_le_countP_of_imp (fun p : α × α => P p.1) (fun p => Q p.2) X fun p hp c => h _ _ c (hR p hp)
    rw [← countP_map_eq_countP_comp P Prod.fst, ← countP_map_eq_countP_comp Q Prod.snd, h1, h2, countP_nsmul_eq_mul, countP_nsmul_eq_mul] at a
    exact Nat.le_of_mul_le_mul_left a hn
  let t : l → Finset l' := fun i => Finset.univ.filter fun j => R i.1 j.1
  have H : ∀ s : Finset l, s.card ≤ (s.biUnion t).card := by
    intro s
    have c := cnt (fun x => ∃ i ∈ s, i.1 = x) (fun y => ∃ i ∈ s, R i.1 y) fun x y ⟨i, hi, e⟩ r => ⟨i, hi, e ▸ r⟩
    rw [countP_eq_card_filter_univ, countP_eq_card_filter_univ] at c
    have b1 : s.card ≤ (Finset.univ.filter fun i : l => ∃ j ∈ s, j.1 = i.1).card :=
      Finset.card_le_card fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hi, rfl⟩
    have b2 : (Finset.univ.filter fun i : l' => ∃ j ∈ s, R j.1 i.1).card ≤ (s.biUnion t).card :=
      Finset.card_le_card fun i hi => by
        obtain ⟨j, hj, r⟩ := (Finset.mem_filter.1 hi).2
        exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_filter.2 ⟨Finset.mem_univ _, r⟩⟩
    exact Nat.le_trans b1 (Nat.le_trans (by convert c) b2)
  obtain ⟨e, ei, he⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 H
  have cd : Multiset.card l = Multiset.card l' := by
    have c1 := congrArg Multiset.card h1
    have c2 := congrArg Multiset.card h2
    rw [Multiset.card_map, Multiset.card_nsmul] at c1 c2
    exact Nat.eq_of_mul_eq_mul_left hn (c1.symm.trans c2)
  have bij : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).2 ⟨ei, by simpa using cd⟩
  refine ⟨Finset.univ.val.map fun i : l => (i.1, (e i).1), ?_, ?_, ?_⟩
  · rw [Multiset.map_map]
    exact Multiset.map_univ_coe l
  · rw [Multiset.map_map]
    have := Multiset.map_univ_coe l'
    conv_rhs => rw [← this, ← Multiset.map_univ_val_equiv (Equiv.ofBijective e bij), Multiset.map_map]
    rfl
  · intro p hp
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hp
    exact (Finset.mem_filter.1 (he i)).2
end CyclicBaseChange.MultisetPairingHall
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.InfiniteExponentBound
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U xu unitaryNormalisation_unitary f_eq)
open CyclicBaseChange.FiniteExponentBound (u1 satake_singleton_eq_local₂ d_nonneg)
theorem exists_unitary_complexParameter_re_eq {k : Fld} [NumberField k] (σ : CF k) (w : CP k) {c : ℤ × ℂ} (m : c ∈ σ.f.parC w) :
    ∃ c' ∈ (U σ).f.parC w, c.2.re = c'.2.re + yy σ := by
  have e := CMBaseChange.ArchimedeanSeparation.complexParameter_twAbs₂ LocalHarmonicAnalysis.locAll.2.1 (uu σ) (yy σ : ℂ) w
  rw [← f_eq σ] at e
  rw [e] at m
  obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.1 m
  exact ⟨c', hc', by simp⟩
theorem exists_weakTensor₂ (I : In) (t : AutomorphicTensorProduct.T1) {k : Fld} [NumberField k] [IsCMField k] (b : Base k) {π u : CF k}
    (uπ : π.f.Unitary) (uU : u.f.Unitary) : ∃ B, IsWeakTensorProduct₂ {π} {u} B := by
  obtain ⟨B, -, s2, -⟩ := t k {π} {u} b (u1 uπ) (u1 uU)
  refine ⟨B, ?_⟩
  have ev := (Function.Involutive.injective (AutomorphicTensorProduct.conjPlace_conjPlace₂ (k := k))).tendsto_cofinite.eventually
    (sph_ev I (({π} : Isob k) + {u}))
  filter_upwards [ev, sph_ev I {π}, sph_ev I {u}] with w a b d
  exact (s2 w a b d).2
theorem reach (I : In) (t : AutomorphicTensorProduct.T1) (h : Sh) (s : ComplexExponentsAdd) {k : Fld} [NumberField k] [IsCMField k] (b : Base k) (π : CF k)
    (w : CP k) (δ ν : ℝ) (uπ : π.f.Unitary) (d0 : 0 ≤ δ) (bd : ExponentBoundAE {π} δ) {a : ℤ × ℂ} (ma : a ∈ π.f.parC w)
    (ha : a.2.re = -ν) (hl : δ < ν) (j : ℕ) :
    ∃ (u : CF k) (y : ℝ), u.f.Unitary ∧ |y| ≤ j * δ ∧ ∃ c ∈ u.f.parC w, c.2.re + y ≤ -((j + 1) * ν) := by
  have hν : 0 < ν := d0.trans_lt hl
  induction j with
  | zero => exact ⟨π, 0, uπ, by simp, a, ma, by simp [ha]⟩
  | succ j ih =>
    obtain ⟨u, y, uU, hy, c, mc, hc⟩ := ih
    have c0 : c.2.re ≤ 0 := by
      by_contra n
      push Not at n
      have l := (abs_le.1 hy).1
      have : (j : ℝ) * δ ≤ j * ν := mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg _)
      linarith
    obtain ⟨B, W⟩ := exists_weakTensor₂ I t b uπ uU
    obtain ⟨σ, hσ, c', mc', hc'⟩ := s k b π u B w uπ uU W a ma c mc (by linarith) c0
    obtain ⟨c'', m'', e⟩ := exists_unitary_complexParameter_re_eq σ w mc'
    have hs := h k {π} {u} B δ (u1 uπ) (u1 uU) W d0 bd σ hσ
    refine ⟨U σ, y + yy σ, unitaryNormalisation_unitary σ, ?_, c'', m'', ?_⟩
    · have := abs_add_le y (yy σ)
      push_cast
      linarith
    · push_cast
      linarith
theorem neg_side (hm : RankinSelbergTheory.ArchimedeanComponentProperty) (I : In) (t : AutomorphicTensorProduct.T1) (h : Sh) (s : ComplexExponentsAdd) {k : Fld} [NumberField k] [IsCMField k] (b : Base k)
    (π : CF k) (w : CP k) (δ : ℝ) (uπ : π.f.Unitary) (bd : ExponentBoundAE {π} δ) {a : ℤ × ℂ} (ma : a ∈ π.f.parC w) : -a.2.re ≤ δ := by
  by_contra n
  push Not at n
  have d0 := d_nonneg I uπ bd
  have hp : 0 < -a.2.re - δ := by linarith
  obtain ⟨j, hj⟩ := exists_nat_gt ((1 / 2 - -a.2.re) / (-a.2.re - δ))
  rw [div_lt_iff₀ hp] at hj
  obtain ⟨u, y, uU, hy, c, mc, hc⟩ := reach I t h s b π w δ (-a.2.re) uπ d0 bd ma (by ring) n j
  have sm := (hm k _ u.f u.2 uU).2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq u.f w _).2 rfl) c mc
  have l1 := (abs_lt.1 sm).1
  have l2 := (abs_le.1 hy).1
  nlinarith
theorem bd_dual (I : In) {k : Fld} [NumberField k] {π : CF k} {δ : ℝ} (uπ : π.f.Unitary) (bd : ExponentBoundAE {π} δ) :
    ExponentBoundAE {cf π.f.dual π.2} δ := by
  filter_upwards [bd, sph_ev I {π}] with v c s α mα
  have hv : (π.f.loc v).Sph := s _ (Multiset.mem_singleton_self _)
  have d := BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp π.f π.2 uπ v hv
  have cj := BaseChangeAndInduction.UnitarityOfLifts.sat_conj I.exp π.f π.2 uπ v hv
  rw [satake_singleton_eq_local₂] at mα
  have m' : α ∈ sat (π.f.dual.loc v) := mα
  rw [d.2, ← cj] at m'
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 m'
  rw [RCLike.norm_conj]
  exact c β (by rw [satake_singleton_eq_local₂]; exact hβ)
theorem topI (hm : RankinSelbergTheory.ArchimedeanComponentProperty) (I : In) (t : AutomorphicTensorProduct.T1) (h : Sh) (s : ComplexExponentsAdd) : InfinitePlaceExponentBound := by
  intro k _ _ b π δ uπ bd w a ma
  refine abs_le.2 ⟨?_, ?_⟩
  · have := neg_side hm I t h s b π w δ uπ bd ma
    linarith
  · have L := (LocalHarmonicAnalysis.locAll.2.1 k _ π.f).2 w
    have m : ((-a.1, -a.2) : ℤ × ℂ) ∈ (cf π.f.dual π.2).f.parC w := by
      show _ ∈ π.f.dual.parC w
      rw [L.2.1]
      exact Multiset.mem_map_of_mem _ ma
    have := neg_side hm I t h s b (cf π.f.dual π.2) w δ uπ.dual (bd_dual I uπ bd) m
    simpa using this
end CyclicBaseChange.InfiniteExponentBound
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.TemperedFromInfinitePlace
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary f_eq)
open BaseChangeAndInduction.Ar (wOf)
def K (M : Multiset (ℤ × ℂ)) (y : ℝ) : ℝ := (M.countP (fun x => x.2.re + y = -1 / 2) : ℝ) / 2
theorem K_zero {M : Multiset (ℤ × ℂ)} (h : ∀ x ∈ M, x.2.re = 0) : K M 0 = 0 := by
  have : M.countP (fun x => x.2.re + 0 = -1 / 2) = 0 := Multiset.countP_eq_zero.2 fun x m => by
    rw [h x m]; norm_num
  rw [K, this]; simp
theorem K_q' {M : Multiset (ℤ × ℂ)} (h : ∀ x ∈ M, x.2.re = 1 / 4 ∨ x.2.re = -1 / 4) : K M (1 / 4) = 0 := by
  have : M.countP (fun x => x.2.re + 1 / 4 = -1 / 2) = 0 := Multiset.countP_eq_zero.2 fun x m => by
    rcases h x m with a | a <;> rw [a] <;> norm_num
  rw [K, this]; simp
theorem K_q {M : Multiset (ℤ × ℂ)} (h : ∀ x ∈ M, x.2.re = 1 / 4 ∨ x.2.re = -1 / 4) :
    K M (-(1 / 4)) = (Multiset.card M : ℝ) / 4 - (M.map fun x => x.2.re).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [K]
  | cons a s ih =>
    have ih' := ih fun x m => h x (Multiset.mem_cons_of_mem m)
    rw [K] at ih' ⊢
    rcases h a (Multiset.mem_cons_self a s) with e | e
    · rw [Multiset.countP_cons_of_neg _ (by rw [e]; norm_num), ih', Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, e]
      push_cast; ring
    · rw [Multiset.countP_cons_of_pos _ (by rw [e]; norm_num), Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, e]
      push_cast
      rw [add_div, ih']; ring
theorem bind_le' {α β : Type*} (X : Multiset α) {f g : α → Multiset β} (h : ∀ x, f x ≤ g x) : X.bind f ≤ X.bind g := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.cons_bind, Multiset.cons_bind]; exact add_le_add (h a) ih
theorem bind_le {α β : Type*} {X' X : Multiset α} {f g : α → Multiset β} (l : X' ≤ X) (h : ∀ x, f x ≤ g x) :
    X'.bind f ≤ X.bind g := by
  obtain ⟨Z, rfl⟩ := Multiset.le_iff_exists_add.1 l
  rw [Multiset.add_bind]
  exact (bind_le' X' h).trans (Multiset.le_add_right _ _)
theorem cnt_pairs (X Y Q : Multiset (ℤ × ℂ)) (h : ∀ c : ℤ × ℂ, c.2.re = -1 / 2 → projectionDatum X Y c ≤ Q.count c) :
    X.countP (fun x => x.2.re + -(1 / 4) = -1 / 2) * Y.countP (fun x => x.2.re + -(1 / 4) = -1 / 2) ≤
      Q.countP (fun x => x.2.re = -1 / 2) := by
  let p : ℤ × ℂ → Prop := fun x => x.2.re + -(1 / 4) = -1 / 2
  let R : Multiset (ℤ × ℂ) := (X.filter p).bind fun x => (Y.filter p).map fun y => x + y
  have hR : R ≤ X.bind fun x => Y.map fun y => x + y :=
    bind_le (Multiset.filter_le _ _) fun x => Multiset.map_le_map (Multiset.filter_le _ _)
  have mR : ∀ c ∈ R, c.2.re = -1 / 2 := fun c m => by
    obtain ⟨x, mx, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨y, my, rfl⟩ := Multiset.mem_map.1 m
    have a := (Multiset.mem_filter.1 mx).2
    have b := (Multiset.mem_filter.1 my).2
    simp only [p] at a b
    simp only [Prod.snd_add, Complex.add_re]
    linarith
  have le : R ≤ Q.filter fun x => x.2.re = -1 / 2 := by
    rw [Multiset.le_iff_count]
    intro c
    by_cases hc : c.2.re = -1 / 2
    · rw [Multiset.count_filter_of_pos (p := fun x : ℤ × ℂ => x.2.re = -1 / 2) hc]
      exact (Multiset.count_le_of_le c hR).trans (h c hc)
    · rw [Multiset.count_eq_zero_of_notMem fun m => hc (mR c m)]
      exact Nat.zero_le _
  have cR : Multiset.card R = X.countP p * Y.countP p := by
    simp only [R, Multiset.card_bind, Function.comp_def, Multiset.card_map, Multiset.map_const', Multiset.sum_replicate,
      smul_eq_mul, Multiset.countP_eq_card_filter]
  have l2 := Multiset.card_le_card le
  rw [cR, ← Multiset.countP_eq_card_filter] at l2
  exact l2
variable {k : Fld} [NumberField k]
theorem par_shift (σ : CF k) (w : CP k) : σ.f.parC w = ((U σ).f.parC w).map fun x => (x.1, x.2 + (yy σ : ℂ)) := by
  conv_lhs => rw [f_eq σ]
  exact TotallyRealFunctoriality.complexParameter_twAbs _ _ w
def H (w : CP k) (σ : CF k) : ℝ := K (σ.f.parC w) 0
theorem H_eq (w : CP k) (σ : CF k) : H w σ = K ((U σ).f.parC w) (yy σ) := by
  rw [H, K, K, par_shift, Multiset.countP_map, Multiset.countP_eq_card_filter]
  simp
theorem sum_H (B : Isob k) (w : CP k) : (B.map (H w)).sum = ((TotallyRealFunctoriality.coI B w).countP (fun x => x.2.re = -1 / 2) : ℝ) / 2 := by
  induction B using Multiset.induction_on with
  | empty => simp [TotallyRealFunctoriality.coI]
  | cons a s ih =>
    have e : H w a = ((a.f.parC w).countP (fun x => x.2.re = -1 / 2) : ℝ) / 2 := by simp [H, K]
    rw [Multiset.map_cons, Multiset.sum_cons, ih, e]
    simp only [TotallyRealFunctoriality.coI, Multiset.cons_bind, Multiset.countP_add]
    push_cast
    ring
theorem sum_th {B : Isob k} (sy : B.map th = B) (w : CP k) : (B.map (H w)).sum = (B.map fun σ => H w (th σ)).sum := by
  conv_lhs => rw [← sy, Multiset.map_map]
  rfl
end CyclicBaseChange.TemperedFromInfinitePlace
end
end
section
open NumberField Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.InfiniteExponentBound
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp QuadraticTowerSquare dbl)
open ComplexEmbedding (conjugate)
variable {F : Fld} [NumberField F]
theorem co_one {χ : Hecke F} (hq : ∀ a, χ.χ a ^ 2 = 1) (w : CP F) (y : ℂˣ) : χ.co w y = 1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y : ℂ) (n := 2) two_pos
  have z0 : z ≠ 0 := fun e => y.ne_zero (by rw [← hz, e]; simp)
  have e : y = (Units.mk0 z z0) ^ 2 := Units.ext (by simpa using hz.symm)
  rw [e, map_pow]
  exact hq _
theorem complexParameter_twist_of_sq_eq_one [IsCMField F] {n : ℕ} (π : Cusp F (Fin n)) {χ : Hecke F} (hq : ∀ a, χ.χ a ^ 2 = 1) (w : CP F) :
    (π.tw χ).parC w = π.parC w := by
  rw [ArchimedeanWhittakerTheory.TemperednessPoleOrders.complexParameter_twist π χ w 0 0 fun y => by rw [co_one hq]; simp [chC]]
  simp
end CyclicBaseChange.InfiniteExponentBound
end
end
section
open NumberField Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.MultisetPairingHall
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp QuadraticTowerSquare dbl)
open ComplexEmbedding (conjugate)
open CyclicBaseChange.InfiniteExponentBound (complexParameter_twist_of_sq_eq_one)
variable {F : Fld} [NumberField F]
theorem pair (l l' : Multiset ℂ) (δ : ℝ) (X : Multiset (ℤ × ℂ)) (n : ℕ) (hn : 0 < n) (hp : pz X = n • l) (hq : antiholomorphicExponents X = n • l')
    (hb : ∀ b ∈ X, |b.2.re| ≤ δ) : ∃ M : Multiset (ℂ × ℂ), M.map Prod.fst = l ∧ M.map Prod.snd = l' ∧
      ∀ p ∈ M, (∃ m : ℤ, p.1 - p.2 = m) ∧ |(p.1 + p.2).re| / 2 ≤ δ := by
  refine hall (fun x y : ℂ => (∃ m : ℤ, x - y = m) ∧ |(x + y).re| / 2 ≤ δ) l l' n hn
    (X.map fun b => (b.2 + (b.1 : ℂ) / 2, b.2 - (b.1 : ℂ) / 2)) ?_ ?_ ?_
  · rw [Multiset.map_map, ← hp]; rfl
  · rw [Multiset.map_map, ← hq]; rfl
  · intro p hp'
    obtain ⟨b, hb', rfl⟩ := Multiset.mem_map.1 hp'
    refine ⟨⟨b.1, by ring⟩, ?_⟩
    have e : (b.2 + (b.1 : ℂ) / 2 + (b.2 - (b.1 : ℂ) / 2)).re = 2 * b.2.re := by
      have : b.2 + (b.1 : ℂ) / 2 + (b.2 - (b.1 : ℂ) / 2) = 2 * b.2 := by ring
      rw [this]; simp
    simp only [e, abs_mul, abs_two]
    have := hb b hb'
    linarith
theorem pC_dbl_eq_two_smul [IsCMField F] {χ : Hecke F} (hq : ∀ a, χ.χ a ^ 2 = 1) (B : Isob F) (w : CP F) :
    Ar.complexPlaceParameters (dbl χ B) w = 2 • Ar.complexPlaceParameters B w := by
  unfold Ar.complexPlaceParameters dbl AutomorphicTensorProduct.twI
  rw [Multiset.add_bind, Multiset.bind_map, two_nsmul]
  congr 1
  exact Multiset.bind_congr fun τ _ => complexParameter_twist_of_sq_eq_one τ.f hq w
theorem cm2 (I : In) (hm : RankinSelbergTheory.ArchimedeanComponentProperty) [IsCMField F] (Q : QuadraticTowerSquare F) (q1 : ∀ a, Q.χ₁.χ a ^ 2 = 1) (q2 : ∀ a, Q.χ₂.χ a ^ 2 = 1)
    (π : CF F) (u : π.f.Unitary) {A' : Isob Q.k} (uA : AutomorphicTensorProduct.Unit A') (W : WBC Q.le {π} A') {δ : ℝ}
    (h : ∀ σ ∈ A', ∀ w', ∀ c ∈ σ.f.parC w', |c.2.re| ≤ δ) (w : CP F) :
    ∃ X : Multiset (ℤ × ℂ), pz X = 4 • pz (π.f.parC w) ∧ antiholomorphicExponents X = 4 • antiholomorphicExponents (π.f.parC w) ∧ ∀ b ∈ X, |b.2.re| ≤ δ := by
  have u1 : AutomorphicTensorProduct.Unit {π} := TotallyRealFunctoriality.unit_one π.2 u
  have db : ∀ {χ : Hecke F} {B : Isob F}, UH χ → AutomorphicTensorProduct.Unit B → AutomorphicTensorProduct.Unit (dbl χ B) := fun q u τ hτ => by
    rcases Multiset.mem_add.1 hτ with m | m
    · exact u τ m
    · obtain ⟨ρ, m', rfl⟩ := Multiset.mem_map.1 m
      exact BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ q (u ρ m')
  have uX : AutomorphicTensorProduct.Unit (dbl Q.χ₁ (dbl Q.χ₂ {π})) := db (TotallyRealFunctoriality.TemperednessDescent.unitary_of_sq_eq_one q1) (db (TotallyRealFunctoriality.TemperednessDescent.unitary_of_sq_eq_one q2) u1)
  obtain ⟨hp, hq⟩ := Ar.pPart_qPart_eq_of_isWeakInduction₂ Q.le I.gammaComparisonOverExtensions₂ I.glob I.fe I.gj0 hm uA uX (TotallyRealFunctoriality.TemperednessDescent.weak_induction_square I.glob Q W) w
  have e : Ar.complexPlaceParameters (dbl Q.χ₁ (dbl Q.χ₂ {π})) w = 4 • π.f.parC w := by
    rw [pC_dbl_eq_two_smul q1, pC_dbl_eq_two_smul q2, smul_smul]
    simp [Ar.complexPlaceParameters]
  refine ⟨Ar.ParameterSumOverPlace Q.le A' w, ?_, ?_, fun b hb => ?_⟩
  · rw [hp, e, pz, pz, Multiset.map_nsmul]
  · rw [hq, e, antiholomorphicExponents, antiholomorphicExponents, Multiset.map_nsmul]
  · obtain ⟨w', -, m⟩ := Multiset.mem_sum.1 hb
    obtain ⟨σ, hσ, m⟩ := Multiset.mem_bind.1 m
    unfold Ar.compatibleEmbeddingParameter at m
    split_ifs at m
    · exact h σ hσ w' b m
    · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 m
      exact h σ hσ w' c hc
theorem re2 (hi : TotallyRealFunctoriality.InfinitesimalCharInSquare) [IsTotallyReal F] (Q : QuadraticTowerSquare F) (π : CF F) (u : π.f.Unitary) {A' : Isob Q.k} (uA : AutomorphicTensorProduct.Unit A')
    (W : WBC Q.le {π} A') {δ : ℝ} (h : ∀ σ ∈ A', ∀ w', ∀ c ∈ σ.f.parC w', |c.2.re| ≤ δ) (φ : F →+* ℂ) :
    ∃ X : Multiset (ℤ × ℂ), pz X = π.f.inf φ ∧ antiholomorphicExponents X = π.f.inf φ ∧ ∀ b ∈ X, |b.2.re| ≤ δ := by
  obtain ⟨φ', e⟩ := InductionLocalClassLemmas.ext_emb Q.le φ
  have cφ : conjugate φ = φ := ComplexEmbedding.isReal_iff.1
    (InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal (InfinitePlace.mk φ)))
  have E1 := hi F Q {π} A' (TotallyRealFunctoriality.unit_one π.2 u) uA W φ'
  have E2 := hi F Q {π} A' (TotallyRealFunctoriality.unit_one π.2 u) uA W (conjugate φ')
  rw [Ar.conj_comp, e, cφ] at E2
  rw [e] at E1
  have i1 : isobaricInfinitesimalCharacter ({π} : Isob F) φ = π.f.inf φ := by simp [isobaricInfinitesimalCharacter]
  rw [i1, Ar.isobaricInfChar_eq_pPart] at E1 E2
  rw [Ar.isobaricEmbeddingParam_conjugate, Ar.pPart_negWeight] at E2
  refine ⟨pE A' φ', E1, E2, fun b hb => ?_⟩
  obtain ⟨σ, hσ, m⟩ := Multiset.mem_bind.1 hb
  rw [Ar.embeddingParam_eq_ite₂ σ.f φ' (Ar.wOf φ') rfl] at m
  split_ifs at m
  · exact h σ hσ _ b m
  · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 m
    exact h σ hσ _ c hc
theorem boundInf2 (H : TotallyRealFunctoriality.TemperednessDescent.Hy) (m : Model) (tg : TGx) (b : BoundTowardsRamanujanAE) (ti : InfinitePlaceExponentBound) : InfinitePlaceBoundTowardRamanujan := by
  intro K _ _ hK f n2 τ l l' i1 i2
  obtain ⟨k, _, σ, pl, tr, -, -, hf⟩ := m K hK
  obtain ⟨π, M⟩ := hf f
  obtain ⟨c, tg', -⟩ := tg k tr
  have u : (ofUnitaryCusp π).f.Unitary := π.2.2
  have rk : (ofUnitaryCusp π).rk = f.n := M.rk
  have bd := b k c tg' (ofUnitaryCusp π) u (by rw [rk]; exact n2)
  rw [rk] at bd
  have e1 := M.inf τ l i1
  have e2 := M.inf _ l' i2
  have fr : {v | ¬ ((ofUnitaryCusp π).f.loc v).Sph}.Finite := by
    refine (Filter.eventually_cofinite.1 (AutomorphicTensorProduct.sph_ev H.hIn {ofUnitaryCusp π})).subset fun v hv c => hv ?_
    exact c _ (Multiset.mem_singleton_self _)
  obtain ⟨Q, A', -, pr, Lf⟩ := TotallyRealFunctoriality.TemperednessDescent.lift_ex H tr (ofUnitaryCusp π) u fr.toFinset fun v hv => fr.mem_toFinset.2 hv
  have hh : ∀ σ' ∈ A', ∀ w', ∀ c ∈ σ'.f.parC w', |c.2.re| ≤ 1 / 2 - 1 / (2 * (f.n / 2 : ℕ)) := fun σ' hσ w' c hc =>
    ti Q.k Q.base σ' _ (Lf.2.2.1 σ' hσ) (CyclicBaseChange.FiniteExponentBound.bd_up Q.le Lf.1 bd hσ) w' c hc
  rcases tr with r | cm
  · have := r
    have cφ : (conjugate τ).comp (σ : k →+* K) = τ.comp (σ : k →+* K) := ComplexEmbedding.isReal_iff.1
      (InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal (InfinitePlace.mk (τ.comp (σ : k →+* K)))))
    rw [cφ] at e2
    obtain ⟨X, a1, a2, a3⟩ := re2 H.hi Q _ u Lf.2.2.1 Lf.1 hh (τ.comp (σ : k →+* K))
    exact pair l l' _ X 1 one_pos (by rw [one_smul]; exact a1.trans e1) (by rw [one_smul]; exact a2.trans e2) a3
  · have := cm
    have q1 := fun a => (pr.1 a).1
    have q2 := fun a => (pr.1 a).2
    have hL : l = pz ((ofUnitaryCusp π).f.parameterAtEmbedding (τ.comp (σ : k →+* K))) := by
      rw [← Ar.infChar_eq_pPart_param]; exact e1.symm
    have hL' : l' = antiholomorphicExponents ((ofUnitaryCusp π).f.parameterAtEmbedding (τ.comp (σ : k →+* K))) := by
      rw [← Ar.pPart_negWeight, ← Ar.embeddingParam_conjugate₂, ← Ar.infChar_eq_pPart_param]; exact e2.symm
    have Ye := Ar.embeddingParam_eq_ite₂ (ofUnitaryCusp π).f (τ.comp (σ : k →+* K)) (Ar.wOf (τ.comp (σ : k →+* K))) rfl
    obtain ⟨X, a1, a2, a3⟩ := cm2 H.hIn H.hm Q q1 q2 _ u Lf.2.2.1 Lf.1 hh (Ar.wOf (τ.comp (σ : k →+* K)))
    split_ifs at Ye
    · rw [Ye] at hL hL'
      exact pair l l' _ X 4 (by norm_num) (by rw [hL]; exact a1) (by rw [hL']; exact a2) a3
    · rw [Ye, Ar.pPart_negWeight] at hL
      rw [Ye, Ar.qPart_negWeight] at hL'
      refine pair l l' _ (Ar.negateWeights₃ X) 4 (by norm_num) (by rw [hL, Ar.pPart_negWeight]; exact a2) (by rw [hL', Ar.qPart_negWeight]; exact a1) fun b hb => ?_
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hb
      exact a3 c hc
end CyclicBaseChange.MultisetPairingHall
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
theorem CyclicBaseChange.boundInf2 (H : TotallyRealFunctoriality.TemperednessDescent.Hy) (m : CyclicBaseChange.Model) (tg : CyclicBaseChange.TGx) (b : CyclicBaseChange.BoundTowardsRamanujanAE) (ti : CyclicBaseChange.InfinitePlaceExponentBound) : CyclicBaseChange.InfinitePlaceBoundTowardRamanujan :=
  CyclicBaseChange.MultisetPairingHall.boundInf2 H m tg b ti
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
theorem CyclicBaseChange.topI (I : AutomorphicTensorProduct.In) (t : AutomorphicTensorProduct.T1) (h : CyclicBaseChange.Sh) (s : CyclicBaseChange.ComplexExponentsAdd) : CyclicBaseChange.InfinitePlaceExponentBound := CyclicBaseChange.InfiniteExponentBound.topI RankinSelbergTheory.Main.ms I t h s
end
end
