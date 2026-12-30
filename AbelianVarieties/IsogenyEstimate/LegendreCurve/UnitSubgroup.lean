import AbelianVarieties.IsogenyEstimate.LegendreCurve.ValuationBound
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace IsogenyEstimate.C.FieldTowerAndLegendreCurveLemmas
open Polynomial WeierstrassCurve.Affine


variable {Om : Type} [Field Om] [CharZero Om] [DecidableEq Om]

theorem wt_cases (a : WithTop ℤ) : a = ⊤ ∨ ∃ n : ℤ, a = (n : WithTop ℤ) := by
  induction a using WithTop.recTopCoe with
  | top => exact Or.inl rfl
  | coe n => exact Or.inr ⟨n, rfl⟩

theorem withTop_int_eq_zero_of_add_add_eq_zero {a b c : WithTop ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 0) : a = 0 ∧ b = 0 := by
  rcases wt_cases a with rfl | ⟨a, rfl⟩
  · simp at h
  rcases wt_cases b with rfl | ⟨b, rfl⟩
  · simp at h
  rcases wt_cases c with rfl | ⟨c, rfl⟩
  · simp at h
  have h' : a + b + c = 0 := by exact_mod_cast h
  have ha' : 0 ≤ a := by exact_mod_cast ha
  have hb' : 0 ≤ b := by exact_mod_cast hb
  have hc' : 0 ≤ c := by exact_mod_cast hc
  constructor
  · have : a = 0 := by omega
    simp [this]
  · have : b = 0 := by omega
    simp [this]

theorem xCoord_neg₅ {l : Om} (P : (Leg l).toAffine.Point) : xc (-P) = xc P := by
  cases P with
  | zero => rfl
  | some x y h => rfl

theorem v0 (hC3 : TorsionAbscissaValuationBound) {l : Om} (hl : l ≠ 0) (hl1 : l ≠ 1) (w : AddValuation Om (WithTop ℤ))
    (hwl : 0 < w l) (n : ℕ) (hn : 0 < n) (hwn : w (n : Om) = 0)
    (T : (Leg l).toAffine.Point) (hT : n • T = 0) (hT0 : T ≠ 0) : 0 ≤ w (xc T) := by
  have h := hC3 Om (Multiplicative (WithTop ℤ)ᵒᵈ) (AddValuation.toValuation w) l hl hl1 T n hn hT hT0
  have e1 : ∀ x, AddValuation.toValuation w x = Multiplicative.ofAdd (OrderDual.toDual (w x)) :=
    fun x => rfl
  rw [e1, e1, e1, hwn] at h
  have h1 : Multiplicative.ofAdd (OrderDual.toDual (0 : WithTop ℤ)) = 1 := rfl
  rw [h1, one_pow, mul_one] at h
  have h2 : Multiplicative.ofAdd (OrderDual.toDual (w l)) ≤ 1 := by
    rw [← h1, Multiplicative.ofAdd_le, OrderDual.toDual_le_toDual]
    exact hwl.le
  rw [max_eq_left h2, ← h1, Multiplicative.ofAdd_le, OrderDual.toDual_le_toDual] at h
  exact h

structure Setting (l : Om) (w : AddValuation Om (WithTop ℤ)) (n : ℕ) : Prop where
  hl : l ≠ 0
  hl1 : l ≠ 1
  hC3 : TorsionAbscissaValuationBound
  hwl : 0 < w l
  hn : 0 < n
  hwn : w (n : Om) = 0
  hw2 : w (2 : Om) = 0
  he0 : n • e0 l hl = 0

section Main
variable {l : Om} {w : AddValuation Om (WithTop ℤ)} {n : ℕ}

theorem Setting.nonneg (hS : Setting l w n) {P : (Leg l).toAffine.Point} (hP : n • P = 0)
    (hP0 : P ≠ 0) : 0 ≤ w (xc P) :=
  v0 hS.hC3 hS.hl hS.hl1 w hS.hwl n hS.hn hS.hwn P hP hP0

theorem Setting.w4 (hS : Setting l w n) : w (4 : Om) = 0 := by
  have : (4 : Om) = 2 * 2 := by norm_num
  rw [this, AddValuation.map_mul, hS.hw2, add_zero]

theorem w_sub_l_of_lt {x : Om} (hx : w x < w l) : w (x - l) = w x := by
  rw [sub_eq_add_neg]
  exact AddValuation.map_add_eq_of_lt_left w (by rwa [AddValuation.map_neg])

theorem unit_add_ne (hS : Setting l w n) {P Q : (Leg l).toAffine.Point} (hP : n • P = 0)
    (hQ : n • Q = 0) (hP0 : P ≠ 0) (hQ0 : Q ≠ 0) (hwP : w (xc P) = 0) (hwQ : w (xc Q) = 0)
    (hPQ : P ≠ Q) (hPnQ : P ≠ -Q) : w (xc (P + Q)) = 0 ∧ w (xc (P - Q)) = 0 := by
  have h := (legendreSumDifferenceFormula_holds Om l hS.hl hS.hl1 P Q hP0 hQ0 hPQ hPnQ).1
  have hs : 0 ≤ w (xc P - xc Q) := AddValuation.map_le_sub w (by rw [hwP]) (by rw [hwQ])
  have hpq : w (xc P * xc Q) = 0 := by rw [AddValuation.map_mul, hwP, hwQ, add_zero]
  have hr : w (xc P * xc Q - l) = 0 := by
    rw [w_sub_l_of_lt (by rw [hpq]; exact hS.hwl), hpq]
  have h2 := congrArg w h
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hr,
    smul_zero] at h2
  have hA : P + Q ≠ 0 := fun h0 => hPnQ (eq_neg_of_add_eq_zero_left h0)
  have hB : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  exact withTop_int_eq_zero_of_add_add_eq_zero (hS.nonneg (by rw [nsmul_add, hP, hQ, add_zero]) hA)
    (hS.nonneg (by rw [nsmul_sub, hP, hQ, sub_zero]) hB) (nsmul_nonneg hs 2) h2

theorem valuation_xc_two_nsmul_eq_zero (hS : Setting l w n) {P : (Leg l).toAffine.Point} (hP : n • P = 0) (hP0 : P ≠ 0)
    (h2P : 2 • P ≠ 0) (hwP : w (xc P) = 0) : w (xc (2 • P)) = 0 := by
  obtain ⟨hf, hx⟩ := legendreDuplicationFormula_holds Om l hS.hl hS.hl1 P hP0 h2P
  have hfe : (f l).eval (xc P) = xc P * (xc P - 1) * (xc P - l) := by simp [f]
  have h4 : (4 : Om) * (f l).eval (xc P) ≠ 0 := mul_ne_zero (by norm_num) hf
  have hx2 : xc (2 • P) * (4 * (f l).eval (xc P)) = (xc P ^ 2 - l) ^ 2 := by
    rw [hx, div_mul_cancel₀ _ h4]
  have hpq : w (xc P ^ 2) = 0 := by rw [AddValuation.map_pow, hwP, smul_zero]
  have hr : w (xc P ^ 2 - l) = 0 := by rw [w_sub_l_of_lt (by rw [hpq]; exact hS.hwl), hpq]
  have hxl : w (xc P - l) = 0 := by rw [w_sub_l_of_lt (by rw [hwP]; exact hS.hwl), hwP]
  have hx1 : 0 ≤ w (xc P - 1) :=
    AddValuation.map_le_sub w (by rw [hwP]) (by rw [AddValuation.map_one])
  have hfn : 0 ≤ w (4 * (f l).eval (xc P)) := by
    rw [hfe, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hS.w4, hwP, hxl]
    simpa using hx1
  have h2 := congrArg w hx2
  rw [AddValuation.map_mul, AddValuation.map_pow, hr, smul_zero] at h2
  have h3 : w (xc (2 • P)) + w (4 * (f l).eval (xc P)) + 0 = 0 := by rw [add_zero]; exact h2
  exact (withTop_int_eq_zero_of_add_add_eq_zero (hS.nonneg (by rw [smul_comm, hP, smul_zero]) h2P) hfn le_rfl h3).1

def Uset (n : ℕ) (w : AddValuation Om (WithTop ℤ)) (P : (Leg l).toAffine.Point) : Prop :=
  n • P = 0 ∧ (P = 0 ∨ w (xc P) = 0)

theorem U_neg {P : (Leg l).toAffine.Point} (hP : Uset n w P) : Uset n w (-P) :=
  ⟨by rw [smul_neg, hP.1, neg_zero],
    hP.2.imp (fun h => by rw [h, neg_zero]) (fun h => by rw [xCoord_neg₅]; exact h)⟩

theorem U_add (hS : Setting l w n) {P Q : (Leg l).toAffine.Point} (hP : Uset n w P)
    (hQ : Uset n w Q) : Uset n w (P + Q) := by
  refine ⟨by rw [nsmul_add, hP.1, hQ.1, add_zero], ?_⟩
  by_cases hs : P + Q = 0
  · exact Or.inl hs
  right
  by_cases hP0 : P = 0
  · subst hP0; rw [zero_add]; exact hQ.2.resolve_left (by rintro rfl; exact hs (add_zero _))
  by_cases hQ0 : Q = 0
  · subst hQ0; rw [add_zero]; exact hP.2.resolve_left hP0
  have hwP := hP.2.resolve_left hP0
  have hwQ := hQ.2.resolve_left hQ0
  by_cases hPQ : P = Q
  · subst hPQ
    rw [← two_nsmul]
    exact valuation_xc_two_nsmul_eq_zero hS hP.1 hP0 (by rwa [two_nsmul]) hwP
  · exact (unit_add_ne hS hP.1 hQ.1 hP0 hQ0 hwP hwQ hPQ
      (fun h => hs (by rw [h, neg_add_cancel]))).1

def C0 (hS : Setting l w n) (C : AddSubgroup (Leg l).toAffine.Point) (hC : ∀ T ∈ C, n • T = 0) :
    AddSubgroup (Leg l).toAffine.Point where
  carrier := {T | T ∈ C ∧ (T = 0 ∨ w (xc T) = 0)}
  zero_mem' := ⟨C.zero_mem, Or.inl rfl⟩
  add_mem' := fun {a b} ha hb =>
    ⟨C.add_mem ha.1 hb.1, (U_add hS ⟨hC a ha.1, ha.2⟩ ⟨hC b hb.1, hb.2⟩).2⟩
  neg_mem' := fun {a} ha => ⟨C.neg_mem ha.1, (U_neg ⟨hC a ha.1, ha.2⟩).2⟩

end Main

section Count
variable {l : Om} {w : AddValuation Om (WithTop ℤ)}

def val (w : AddValuation Om (WithTop ℤ)) (T : (Leg l).toAffine.Point) : ℤ := WithTop.untopD 0 (w (xc T))

end Count

end IsogenyEstimate.C.FieldTowerAndLegendreCurveLemmas
