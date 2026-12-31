import Mathlib
import Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Functoriality.SmallRank.PadicGroups.Characters.GeneralLinearGroup
import Functoriality.SmallRank.LFunctions.DedekindConjecture.SimpleSupercuspidalType
import Functoriality.SmallRank.PadicGroups.Iwahori.SimpleSupercuspidals
section
open scoped Topology ENNReal ComplexConjugate Classical
open NumberField MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.SimpleSupercuspidalPlace
open SymplecticTransfer SimpleTraceFormula SimpleTraceFormula.SimpleSupercuspidal
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {r : ℝ} [V : Val (Fv F v) n r]
theorem I_of {a : GLv (Fin n) v} (h1 : a ∈ IntegralGLSubgroup v (Fin n)) (h2 : B r 0 a.val) : a ∈ I (Fv F v) n r := by
  obtain ⟨-, -, i1, -⟩ := iwahoriBruhat F v n (unif v) (norm_unif v)
  have iw : ∀ a ∈ AutomorphicRepresentationsGL.Iw v n, B r 0 a.val := fun a ha => B.mem_iwahoriOrder_of_norm (mem_integralGLSubgroup.1 ((i1 a).1 ha).1).1 ((i1 a).1 ha).2
  have ha : a ∈ AutomorphicRepresentationsGL.Iw v n := (i1 a).2 ⟨h1, fun _ _ h => h2.low h⟩
  exact ⟨h2, iw _ (inv_mem ha)⟩
theorem I_integralGLSubgroup {a : GLv (Fin n) v} (h : a ∈ I (Fv F v) n r) : a ∈ IntegralGLSubgroup v (Fin n) := mem_integralGLSubgroup.2 ⟨h.1.int, h.2.int⟩
theorem I_eq : I (Fv F v) n r = AutomorphicRepresentationsGL.Iw v n := by
  obtain ⟨-, -, i1, -⟩ := iwahoriBruhat F v n (unif v) (norm_unif v)
  ext a
  refine ⟨fun h => (i1 a).2 ⟨I_integralGLSubgroup h, fun _ _ l => h.1.low l⟩, fun h => I_of ((i1 a).1 h).1 ?_⟩
  exact B.mem_iwahoriOrder_of_norm (mem_integralGLSubgroup.1 ((i1 a).1 h).1).1 ((i1 a).1 h).2
theorem B_one_Sm : B r 1 (SuperdiagonalOnesMatrix n : M (Fv F v) n) := fun i j => by
  simp only [SuperdiagonalOnesMatrix, of_apply]
  split_ifs with e
  · rw [norm_one, show (j : ℤ) - i - 1 = 0 by omega, zpow_zero]
  · simpa using (zpow_pos (r0 (V := V)) _).le
theorem B_two_Rm_Pn (hn : 2 ≤ n) (l : Fin n → Fv F v) (hl : ∀ i, ‖l i - 1‖ < 1) : B r 2 (CompanionLastRowMatrix n (Pn l) : M (Fv F v) n) := fun i j => by
  simp only [CompanionLastRowMatrix, of_apply]
  split_ifs with e
  · rw [norm_neg]
    have h0 : (0 : ℝ) ≤ r ^ (-(n : ℤ)) := (zpow_pos (r0 (V := V)) _).le
    have h1 : r ^ (-(n : ℤ)) ≤ 1 := by rw [← zpow_zero r, rle (V := V)]; omega
    refine (coeff_le Finset.univ (fun i => l i - 1) h0 h1 (fun i => small (V := V) (hl i)) j).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, ← zpow_natCast, ← _root_.zpow_mul, rle (V := V)]
    have := j.2
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n = j + m + 1 := ⟨n - j - 1, by omega⟩
    rw [show n - (j : ℕ) = m + 1 by omega]
    have h2 : (i : ℤ) = n - 1 := by omega
    have h3 : (n : ℤ) = j + m + 1 := by exact_mod_cast hm
    rw [h2]; push_cast
    have h4 : (2 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  · simpa using (zpow_pos (r0 (V := V)) _).le
def IsUnipotentCompanionForm (r : ℝ) (g : GLv (Fin n) v) : Prop := ∃ R : M (Fv F v) n, g.val = 1 + (SuperdiagonalOnesMatrix n + R) ∧ B r 2 R ∧
  ∀ i j : Fin n, (i : ℕ) + 1 ≠ n → R i j = 0
theorem ex_comp (hn : 2 ≤ n) {γ : GLv (Fin n) v} {ξ : Fin n → Fv F v} (hs : DedekindConjecture.Spl γ) (hd : (cyc γ.val ξ).det ≠ 0) :
    ∃ H : GLv (Fin n) v, H.val = cyc (γ.val - 1) ξ ∧ IsUnipotentCompanionForm r (H * γ * H⁻¹) ∧ ‖(H * γ * H⁻¹).val.det‖ = 1 := by
  obtain ⟨l, -, hl, hc⟩ := hs
  have h0 := det_cyc γ.val ξ hd
  let H : GLv (Fin n) v := GeneralLinearGroup.mkOfDetNeZero _ h0
  have hH : H.val = cyc (γ.val - 1) ξ := rfl
  have e2 : H.val * (H⁻¹).val = 1 := Units.mul_inv H
  have e1 := comp_form γ.val ξ l hc
  rw [← hH] at e1
  refine ⟨H, hH, ⟨CompanionLastRowMatrix n (Pn l), ?_, B_two_Rm_Pn hn l hl, fun i j e => by simp [CompanionLastRowMatrix, e]⟩, ?_⟩
  · simp only [Units.val_mul]
    calc H.val * γ.val * (H⁻¹).val = H.val * (γ.val - 1) * (H⁻¹).val + H.val * (H⁻¹).val := by noncomm_ring
      _ = 1 + (SuperdiagonalOnesMatrix n + CompanionLastRowMatrix n (Pn l)) := by rw [← e1, mul_assoc, e2, mul_one, add_comm]
  · have e3 : H.val.det * (H⁻¹).val.det = 1 := by rw [← det_mul, e2, det_one]
    simp only [Units.val_mul, det_mul]
    rw [mul_right_comm, e3, one_mul, det_eq_sign_charpoly_coeff, hc, coeff_zero_eq_eval_zero, eval_prod, norm_mul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
    exact Finset.prod_eq_one fun i _ => by simpa using norm_eq_one_of_norm_sub_one_lt_one₁₀ (hl i)
theorem mem_J {g : GLv (Fin n) v} (hc : IsUnipotentCompanionForm r g) (hd : ‖g.val.det‖ = 1) : g ∈ J (Fv F v) n r := by
  obtain ⟨R, e, hR, -⟩ := hc
  have hC : B r 1 (SuperdiagonalOnesMatrix n + R) := B_one_Sm.add (hR.mono (by omega))
  have h0 : B r 0 g.val := by rw [e]; exact B.one.add (hC.mono (by omega))
  exact ⟨I_of (mem_integralGL_iff_norm_det.2 ⟨h0.int, hd⟩) h0, 1, by simp, by simpa [e] using hC⟩
theorem filtration_pow {m : ℤ} {a : M (Fv F v) n} (h : B r m a) (j : ℕ) : B r (m * j) (a ^ j) := by
  induction j with
  | zero => simpa using B.one
  | succ j ih => rw [pow_succ]; convert ih.mul h using 1; push_cast; ring
theorem companion_pow_row_zero (hn : 0 < n) {R : M (Fv F v) n} (hR : ∀ i j : Fin n, (i : ℕ) + 1 ≠ n → R i j = 0) (i : ℕ) (hi : i < n) (j : Fin n) :
    ((SuperdiagonalOnesMatrix n + R : M (Fv F v) n) ^ i) ⟨0, hn⟩ j = if (j : ℕ) = i then 1 else 0 := by
  induction i generalizing j with
  | zero => simp [one_apply, Fin.ext_iff, eq_comm]
  | succ i ih =>
    rw [pow_succ, mul_apply, Finset.sum_eq_single ⟨i, by omega⟩]
    · rw [ih (by omega), if_pos rfl, one_mul, Matrix.add_apply, hR _ _ (by simp; omega), add_zero]; simp [SuperdiagonalOnesMatrix]
    · intro b _ hb
      rw [ih (by omega) b, if_neg fun c => hb (Fin.ext c), zero_mul]
    · simp
theorem row_eq (hn : 0 < n) {R K Y : M (Fv F v) n} (hR : ∀ i j : Fin n, (i : ℕ) + 1 ≠ n → R i j = 0)
    (h : K * Y = (SuperdiagonalOnesMatrix n + R) * K) (i j : Fin n) : K i j = (K * Y ^ (i : ℕ)) ⟨0, hn⟩ j := by
  rw [(show SemiconjBy K Y (SuperdiagonalOnesMatrix n + R) from h).pow_right i |>.eq, mul_apply,
    Finset.sum_eq_single i]
  · rw [companion_pow_row_zero hn hR _ i.2, if_pos rfl, one_mul]
  · intro b _ hb; rw [companion_pow_row_zero hn hR _ i.2, if_neg fun c => hb (Fin.ext c), zero_mul]
  · simp
theorem k_conj (g k : GLv (Fin n) v) : k.val * ((k⁻¹ * g * k).val - 1) = (g.val - 1) * k.val := by
  simp only [Units.val_mul, mul_sub, sub_mul, mul_one, one_mul]
  rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
theorem int_k (hn : 0 < n) {g k : GLv (Fin n) v} (hc : IsUnipotentCompanionForm r g) (hK : k⁻¹ * g * k ∈ IntegralGLSubgroup v (Fin n))
    (h0 : ∀ j, ‖k.val ⟨0, hn⟩ j‖ ≤ 1) : IsIntegralMatrix₃ v k.val := by
  obtain ⟨R, e, hR, hz⟩ := hc
  have hk := k_conj g k
  rw [e, add_sub_cancel_left] at hk
  have hY : IsIntegralMatrix₃ v ((k⁻¹ * g * k).val - 1) := fun i j =>
    norm_sub_le_of_le_local ((mem_integralGLSubgroup.1 hK).1 i j) (IsIntegralMatrix₃.one (v := v) i j)
  have hP : ∀ i : ℕ, IsIntegralMatrix₃ v (((k⁻¹ * g * k).val - 1) ^ i) := fun i => by
    induction i with
    | zero => simpa using IsIntegralMatrix₃.one (v := v)
    | succ i ih => rw [pow_succ]; exact ih.mul hY
  intro i j
  rw [row_eq hn hz hk i j, mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun l _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (h0 l) (norm_nonneg _) (hP _ l j)
end DedekindConjecture.SimpleSupercuspidalPlace
end
end
section
open scoped Topology ENNReal ComplexConjugate Classical
open NumberField MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.SimpleSupercuspidalPlace
open SymplecticTransfer SimpleTraceFormula SimpleTraceFormula.SimpleSupercuspidal
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {r : ℝ} [V : Val (Fv F v) n r]
theorem supp {g k : GLv (Fin n) v} (hc : IsUnipotentCompanionForm r g) (hk : k ∈ IntegralGLSubgroup v (Fin n)) (ha : k⁻¹ * g * k ∈ J (Fv F v) n r) :
    k ∈ I (Fv F v) n r := by
  have hn := V.hn
  obtain ⟨R, e, hR, hz⟩ := hc
  obtain ⟨-, s, hs, hN⟩ := ha
  have hkc := k_conj g k
  rw [e, add_sub_cancel_left] at hkc
  generalize hY : (k⁻¹ * g * k).val - 1 = Y at hkc
  have eN : (k⁻¹ * g * k).val - s • 1 = Y - (s - 1) • 1 := by rw [← hY, sub_smul, one_smul]; abel
  rw [eN] at hN
  generalize hu : s - 1 = u at hN
  have hu1 : ‖u‖ ≤ 1 := by rw [← hu]; exact norm_sub_le_of_le_local hs.le norm_one.le
  have hY0 : B r 0 Y := by
    have := (hN.mono (m' := 0) (by omega)).add (B.one.iwahoriFiltration_smul_of_norm_le_one hu1)
    simpa using this
  have hC : B r 1 (SuperdiagonalOnesMatrix n + R) := B_one_Sm.add (hR.mono (by omega))
  have hp : ∀ j : ℕ, B r 1 (Y ^ j - (u ^ j) • 1) := fun j => by
    induction j with
    | zero => simpa using B.zero
    | succ j ih =>
      have := (ih.mul' hY0 (e := 1) (by omega)).add (hN.iwahoriFiltration_smul_of_norm_le_one (c := u ^ j) (by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu1))
      convert this using 1
      simp only [pow_succ, sub_mul, smul_sub, smul_smul, smul_mul_assoc, one_mul, mul_smul_comm]
      abel
  have hCn := filtration_pow hC n
  have e3 : Y ^ n = (k⁻¹).val * (SuperdiagonalOnesMatrix n + R) ^ n * k.val := by
    rw [mul_assoc, ← ((show SemiconjBy k.val Y (SuperdiagonalOnesMatrix n + R) from hkc).pow_right n).eq, ← mul_assoc, Units.inv_mul, one_mul]
  have e4 : ‖(Y ^ n) ⟨0, hn⟩ ⟨0, hn⟩‖ < 1 := by
    have h1 : ∀ i j, ‖((SuperdiagonalOnesMatrix n + R : M (Fv F v) n) ^ n) i j‖ ≤ r ^ (-1 : ℤ) := fun i j =>
      (hCn i j).trans ((rle (V := V)).2 (by have := i.2; have := j.2; omega))
    rw [e3]
    refine (nmul (nmul (mem_integralGLSubgroup.1 hk).2 h1) (mem_integralGLSubgroup.1 hk).1 _ _).trans_lt ?_
    simpa using (rlt (V := V) (x := -1) (y := 0)).2 (by simp)
  have e5 : ‖u ^ n‖ < 1 := by
    have h2 := (hp n).dlt ⟨0, hn⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h2
    rw [show u ^ n = (Y ^ n) ⟨0, hn⟩ ⟨0, hn⟩ + -((Y ^ n) ⟨0, hn⟩ ⟨0, hn⟩ - u ^ n) by ring]
    exact norm_add_lt_of_lt_local e4 (by rwa [norm_neg])
  have e6 : ‖u‖ < 1 := by
    by_contra c
    rw [norm_pow, le_antisymm hu1 (not_lt.1 c), one_pow] at e5
    exact lt_irrefl _ e5
  have hY1 : B r 1 Y := by
    have := hN.add (B.smul (m := 1) (small1 (V := V) e6) B.one (by simp))
    simpa using this
  refine I_of hk fun i j => ?_
  rw [row_eq hn hz hkc i j, mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_pos (r0 (V := V)) _).le fun l _ => ?_
  rw [norm_mul]
  refine (mul_le_mul ((mem_integralGLSubgroup.1 hk).1 _ _) (filtration_pow hY1 i l j) (norm_nonneg _) zero_le_one).trans ?_
  rw [one_mul, rle (V := V)]
  have := l.2
  omega
theorem conj_J {g k : GLv (Fin n) v} (hc : IsUnipotentCompanionForm r g) (hd : ‖g.val.det‖ = 1) (hk : k ∈ I (Fv F v) n r) :
    k⁻¹ * g * k ∈ J (Fv F v) n r := by
  simpa using conj_mem_iwahoriUnits (d := 0) (x := k⁻¹) hk.2 (by simpa using hk.1) (mem_J hc hd)
variable (hn : 2 ≤ n)
include hn
def ia (i : Fin (n - 1)) : Fin n := ⟨i, by have := i.2; omega⟩
def ib (i : Fin (n - 1)) : Fin n := ⟨i + 1, by have := i.2; omega⟩
variable (D : Dat (Fv F v) n r)
theorem sig (i : Fin (n - 1)) : D.σ (ia hn i) = ib hn i :=
  Fin.ext (by rw [D.hσ]; simp only [ia, ib]; exact Nat.mod_eq_of_lt (by have := i.2; omega))
theorem gam (i : Fin (n - 1)) : ‖D.γ (ia hn i)‖ = 1 := by
  rw [D.hγ, sig]
  simp only [ia, ib]
  rw [show (((i : ℕ) + 1 : ℕ) : ℤ) - (i : ℕ) - 1 = 0 by push_cast; ring, zpow_zero]
theorem datum_gamma_ne_zero (i : Fin (n - 1)) : D.γ (ia hn i) ≠ 0 := norm_ne_zero_iff.1 (by rw [gam]; exact one_ne_zero)
theorem shiftMatrix_eq_sum_elementary : (SuperdiagonalOnesMatrix n : M (Fv F v) n) = ∑ i : Fin (n - 1), D.X (ia hn i) (D.γ (ia hn i))⁻¹ := by
  have e : ∀ i, D.X (ia hn i) (D.γ (ia hn i))⁻¹ = single (ia hn i) (ib hn i) 1 := fun i => by
    rw [Dat.X, sig, inv_mul_cancel₀ (datum_gamma_ne_zero hn D i)]
  simp only [e]
  refine Matrix.ext fun p q => ?_
  rw [Matrix.sum_apply]
  simp only [SuperdiagonalOnesMatrix, of_apply, single_apply]
  by_cases hq : (q : ℕ) = p + 1
  · rw [if_pos hq, Finset.sum_eq_single (⟨p, by have := q.2; omega⟩ : Fin (n - 1))]
    · rw [if_pos ⟨Fin.ext rfl, Fin.ext hq.symm⟩]
    · intro b _ hb
      rw [if_neg fun c => hb (Fin.ext (show (b : ℕ) = p from congrArg Fin.val c.1))]
    · simp
  · rw [if_neg hq]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg fun c => hq ?_]
    have h1 := congrArg Fin.val c.1
    have h2 := congrArg Fin.val c.2
    simp only [ia, ib] at h1 h2
    omega
omit hn in
theorem L_sum {ι : Type} (s : Finset ι) (f : ι → M (Fv F v) n) : D.L (∑ i ∈ s, f i) = ∏ i ∈ s, D.L (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using D.L_two B.zero
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, D.L_add, ih]
theorem chi_val {g k : GLv (Fin n) v} (hc : IsUnipotentCompanionForm r g) (hk : k ∈ I (Fv F v) n r) : D.χ (k⁻¹ * g * k) =
    ∏ i : Fin (n - 1), D.ψ ((k⁻¹).val (ia hn i) (ia hn i) * (D.γ (ia hn i))⁻¹ * k.val (ib hn i) (ib hn i)) := by
  obtain ⟨R, e, hR, hz⟩ := hc
  have e1 : (k⁻¹ * g * k).val - 1 = (k⁻¹).val * SuperdiagonalOnesMatrix n * k.val + (k⁻¹).val * R * k.val := by
    simp only [Units.val_mul, e, mul_add, add_mul, mul_one]
    rw [Units.inv_mul]; abel
  have h2 : B r 2 ((k⁻¹).val * R * k.val) := (hk.2.mul hR).mul' hk.1 (by omega)
  have hB : B r 1 ((k⁻¹ * g * k).val - 1) := by
    rw [e1]; exact ((hk.2.mul B_one_Sm).mul' hk.1 (by omega)).add (h2.mono (by omega))
  rw [D.chi_one hB, e1, D.L_add, D.L_two h2, mul_one, shiftMatrix_eq_sum_elementary hn D, Finset.mul_sum, Finset.sum_mul, L_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [D.LF hk.2 hk.1 (ia hn i) (by rw [norm_inv, gam, inv_one]), sig]
end DedekindConjecture.SimpleSupercuspidalPlace
end
end
section
open scoped Topology ENNReal ComplexConjugate Classical
open NumberField MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.SimpleSupercuspidalPlace
open SymplecticTransfer SimpleTraceFormula SimpleTraceFormula.SimpleSupercuspidal
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {r : ℝ} [V : Val (Fv F v) n r]
def dd (c : Fin (n - 1) → (Fv F v)ˣ) (j : Fin n) : (Fv F v)ˣ := ∏ m : Fin (n - 1), if (m : ℕ) < j then c m else 1
theorem diagEntry_succ_eq_mul (hn : 2 ≤ n) (c : Fin (n - 1) → (Fv F v)ˣ) (i : Fin (n - 1)) : dd c (ib hn i) = dd c (ia hn i) * c i := by
  have e : ∀ m : Fin (n - 1), (if (m : ℕ) < ib hn i then c m else 1) =
      (if (m : ℕ) < ia hn i then c m else 1) * (if m = i then c m else 1) := fun m => by
    have a1 : ((ib hn i : Fin n) : ℕ) = i + 1 := rfl
    have a2 : ((ia hn i : Fin n) : ℕ) = i := rfl
    rw [a1, a2]
    by_cases h1 : (m : ℕ) < i
    · rw [if_pos (show (m : ℕ) < i + 1 by omega), if_pos h1, if_neg (fun c => by rw [c] at h1; exact lt_irrefl _ h1), mul_one]
    · by_cases h2 : m = i
      · rw [if_pos (show (m : ℕ) < i + 1 by rw [h2]; omega), if_neg h1, if_pos h2, one_mul]
      · have h3 : (m : ℕ) ≠ i := fun c => h2 (Fin.ext c)
        rw [if_neg (show ¬ (m : ℕ) < i + 1 by omega), if_neg h1, if_neg h2, one_mul]
  simp only [dd, e, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
theorem norm_dd_eq_one {c : Fin (n - 1) → (Fv F v)ˣ} (hc : ∀ m, ‖(c m).val‖ = 1) (j : Fin n) : ‖(dd c j).val‖ = 1 := by
  simp only [dd, Units.coe_prod, norm_prod]
  refine Finset.prod_eq_one fun m _ => ?_
  split_ifs <;> simp [hc]
def dl (c : Fin (n - 1) → (Fv F v)ˣ) : GLv (Fin n) v := dg (dd c)
theorem dl_mem_I_of_norm_eq_one {c : Fin (n - 1) → (Fv F v)ˣ} (hc : ∀ m, ‖(c m).val‖ = 1) : dl c ∈ I (Fv F v) n r :=
  ⟨B.diag fun i => by simp [norm_dd_eq_one hc], B.diag fun i => by
    have := norm_dd_eq_one hc i
    simp [this]⟩
theorem diagElement_mul_apply_diag (c : Fin (n - 1) → (Fv F v)ˣ) (k : GLv (Fin n) v) (p : Fin n) :
    (dl c * k).val p p = (dd c p).val * k.val p p := by
  rw [Units.val_mul, show (dl c).val = diagonal _ from rfl, diagonal_mul]
theorem inv_diagElement_mul_apply_diag (c : Fin (n - 1) → (Fv F v)ˣ) (k : GLv (Fin n) v) (p : Fin n) :
    ((dl c * k)⁻¹).val p p = (k⁻¹).val p p * ((dd c p)⁻¹).val := by
  rw [_root_.mul_inv_rev, Units.val_mul, show ((dl c)⁻¹).val = diagonal _ from rfl, mul_diagonal]
variable (hn : 2 ≤ n) (D : Dat (Fv F v) n r)
def yk (k : GLv (Fin n) v) (i : Fin (n - 1)) : Fv F v :=
  (k⁻¹).val (ia hn i) (ia hn i) * (D.γ (ia hn i))⁻¹ * k.val (ib hn i) (ib hn i)
theorem norm_yk_eq_one {k : GLv (Fin n) v} (hk : k ∈ I (Fv F v) n r) (i : Fin (n - 1)) : ‖yk hn D k i‖ = 1 := by
  rw [yk, norm_mul, norm_mul, norm_inv, gam, (dunit hk.2 hk.1 (Units.inv_mul k) _).1,
    (dunit hk.1 hk.2 (Units.mul_inv k) _).1]
  simp
theorem character_conj_diagElement_eq_prod {g k : GLv (Fin n) v} (hc : IsUnipotentCompanionForm r g) (hk : k ∈ I (Fv F v) n r) {c : Fin (n - 1) → (Fv F v)ˣ}
    (hcn : ∀ m, ‖(c m).val‖ = 1) : D.χ ((dl c * k)⁻¹ * g * (dl c * k)) = ∏ i, D.ψ ((c i).val * yk hn D k i) := by
  rw [chi_val hn D hc (mul_mem (dl_mem_I_of_norm_eq_one hcn) hk)]
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  rw [diagElement_mul_apply_diag, inv_diagElement_mul_apply_diag, diagEntry_succ_eq_mul, yk, Units.val_mul]
  have h := Units.inv_mul (dd c (ia hn i))
  generalize (dd c (ia hn i)).val = a at h ⊢
  generalize ((dd c (ia hn i))⁻¹).val = a' at h ⊢
  linear_combination ((k⁻¹).val (ia hn i) (ia hn i) * (D.γ (ia hn i))⁻¹ * (c i).val * k.val (ib hn i) (ib hn i)) * h
theorem sum_c {U : Finset (Fv F v)ˣ} (hU : ∀ y : Fv F v, ‖y‖ = 1 → ∑ u ∈ U, D.ψ (u.val * y) = -1)
    {y : Fin (n - 1) → Fv F v} (hy : ∀ i, ‖y i‖ = 1) :
    ∑ c ∈ Fintype.piFinset (fun _ : Fin (n - 1) => U), ∏ i, D.ψ ((c i).val * y i) = (-1) ^ (n - 1) := by
  rw [← Finset.prod_univ_sum (fun _ => U) (fun i u => D.ψ (u.val * y i))]
  simp [hU _ (hy _)]
variable [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ]
def ConjugationAverage (t : SimpleSupercuspidalType v n) (g : GLv (Fin n) v) : ℂ :=
  ∫ k, (IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v)).indicator (fun k => t.f 0 (k⁻¹ * g * k)) k ∂μ
omit hn in
theorem conjugationAverage_conj (t : SimpleSupercuspidalType v n) {δ : GLv (Fin n) v} (hδ : δ ∈ IntegralGLSubgroup v (Fin n)) (g : GLv (Fin n) v) :
    ConjugationAverage μ t (δ⁻¹ * g * δ) = ConjugationAverage μ t g := by
  unfold ConjugationAverage
  rw [← integral_mul_left_eq_self (μ := μ) (fun k => (IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v)).indicator
    (fun k => t.f 0 (k⁻¹ * g * k)) k) δ]
  congr 1
  funext k
  by_cases hk : k ∈ IntegralGLSubgroup v (Fin n)
  · rw [Set.indicator_of_mem (show k ∈ (IntegralGLSubgroup v (Fin n) : Set _) from hk),
      Set.indicator_of_mem (show δ * k ∈ (IntegralGLSubgroup v (Fin n) : Set _) from mul_mem hδ hk)]
    congr 1; group
  · have : δ * k ∉ IntegralGLSubgroup v (Fin n) := fun h => hk (by simpa using mul_mem (inv_mem hδ) h)
    rw [Set.indicator_of_notMem (show k ∉ (IntegralGLSubgroup v (Fin n) : Set _) from hk),
      Set.indicator_of_notMem (show δ * k ∉ (IntegralGLSubgroup v (Fin n) : Set _) from this)]
omit hn in
theorem integrable_indicator_conj (t : SimpleSupercuspidalType v n) (g : GLv (Fin n) v) :
    Integrable ((IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v)).indicator (fun k => t.f 0 (k⁻¹ * g * k))) μ := by
  refine (integrable_indicator_iff integralGLSubgroup_compact.measurableSet).2
    (ContinuousOn.integrableOn_compact integralGLSubgroup_compact (Continuous.continuousOn ?_))
  have h : Continuous (t.f 0) := (SimpleSupercuspidal.NormalisedCharacterType.testFunction_locallyConstant_compactSupport t.ty 0).1.continuous
  exact h.comp ((continuous_inv.mul continuous_const).mul continuous_id)
omit hn in
theorem f_eq {t : SimpleSupercuspidalType v n} (hJ : t.J = J (Fv F v) n r) (hχ : t.χ = D.χ) (x : GLv (Fin n) v) :
    t.f 0 x = if x ∈ J (Fv F v) n r then conj (D.χ x) else 0 := by
  simp [SimpleSupercuspidalType.f, hJ, hχ]
theorem I_real : μ.real (I (Fv F v) n r : Set (GLv (Fin n) v)) ≠ 0 := by
  obtain ⟨h1, h2, -, -⟩ := iwahoriBruhat F v n (unif v) (norm_unif v)
  rw [I_eq (V := V)]
  exact (ENNReal.toReal_pos (h1.measure_pos μ ⟨1, one_mem _⟩).ne' h2.measure_lt_top.ne).ne'
include hn in
theorem conjugationAverage_ne_zero {t : SimpleSupercuspidalType v n} (hJ : t.J = J (Fv F v) n r) (hχ : t.χ = D.χ) {g : GLv (Fin n) v} (hc : IsUnipotentCompanionForm r g)
    (hd : ‖g.val.det‖ = 1) : ConjugationAverage μ t g ≠ 0 := by
  obtain ⟨U, hU1, hU2⟩ := exists_units_characterSum_eq_neg_one D hn
  have hcn : ∀ c ∈ Fintype.piFinset (fun _ : Fin (n - 1) => U), ∀ m, ‖(c m).val‖ = 1 := fun c hc m =>
    hU1 _ (Fintype.mem_piFinset.1 hc m)
  have e0 : ∀ (c : Fin (n - 1) → (Fv F v)ˣ) (k : GLv (Fin n) v), k⁻¹ * ((dl c)⁻¹ * g * dl c) * k = (dl c * k)⁻¹ * g * (dl c * k) :=
    fun c k => by group
  have pt : ∀ k, ∑ c ∈ Fintype.piFinset (fun _ : Fin (n - 1) => U), (IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v)).indicator
      (fun k => t.f 0 (k⁻¹ * ((dl c)⁻¹ * g * dl c) * k)) k =
      (I (Fv F v) n r : Set (GLv (Fin n) v)).indicator (fun _ => (-1 : ℂ) ^ (n - 1)) k := fun k => by
    by_cases hk : k ∈ IntegralGLSubgroup v (Fin n)
    · simp only [Set.indicator_of_mem (show k ∈ (IntegralGLSubgroup v (Fin n) : Set _) from hk), e0]
      by_cases hI : k ∈ I (Fv F v) n r
      · rw [Set.indicator_of_mem (show k ∈ (I (Fv F v) n r : Set _) from hI)]
        have : ∀ c ∈ Fintype.piFinset (fun _ : Fin (n - 1) => U), t.f 0 ((dl c * k)⁻¹ * g * (dl c * k)) =
            conj (∏ i, D.ψ ((c i).val * yk hn D k i)) := fun c h => by
          rw [f_eq D hJ hχ, if_pos (conj_J hc hd (mul_mem (dl_mem_I_of_norm_eq_one (hcn c h)) hI)), character_conj_diagElement_eq_prod hn D hc hI (hcn c h)]
        rw [Finset.sum_congr rfl this, ← map_sum, sum_c D hU2 (norm_yk_eq_one hn D hI)]
        simp
      · rw [Set.indicator_of_notMem (show k ∉ (I (Fv F v) n r : Set _) from hI)]
        refine Finset.sum_eq_zero fun c h => ?_
        rw [f_eq D hJ hχ, if_neg fun hh => hI ?_]
        have hd' : dl c ∈ I (Fv F v) n r := dl_mem_I_of_norm_eq_one (hcn c h)
        have h1 := supp hc (mul_mem (I_integralGLSubgroup hd') hk) hh
        simpa using mul_mem (inv_mem hd') h1
    · have h1 : k ∉ (I (Fv F v) n r : Set _) := fun h => hk (I_integralGLSubgroup h)
      simp only [Set.indicator_of_notMem (show k ∉ (IntegralGLSubgroup v (Fin n) : Set _) from hk), Set.indicator_of_notMem h1,
        Finset.sum_const_zero]
  have s1 : ∑ c ∈ Fintype.piFinset (fun _ : Fin (n - 1) => U), ConjugationAverage μ t ((dl c)⁻¹ * g * dl c) =
      (μ.real (I (Fv F v) n r : Set (GLv (Fin n) v)) : ℂ) * (-1) ^ (n - 1) := by
    unfold ConjugationAverage
    rw [← integral_finsetSum _ fun c _ => integrable_indicator_conj μ t _]
    simp only [pt]
    obtain ⟨h1, -, -, -⟩ := iwahoriBruhat F v n (unif v) (norm_unif v)
    rw [integral_indicator_const _ (by rw [I_eq (V := V)]; exact h1.measurableSet), Complex.real_smul]
  rw [Finset.sum_congr rfl fun c h => conjugationAverage_conj μ t (I_integralGLSubgroup (dl_mem_I_of_norm_eq_one (V := V) (hcn c h))) g, Finset.sum_const, nsmul_eq_mul] at s1
  intro h0
  rw [h0, mul_zero] at s1
  have := (mul_eq_zero.1 s1.symm).resolve_right (pow_ne_zero _ (by norm_num))
  exact I_real μ (Complex.ofReal_eq_zero.1 this)
end DedekindConjecture.SimpleSupercuspidalPlace
end
end
section
open scoped Topology ENNReal ComplexConjugate Classical
open NumberField MeasureTheory Filter Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.SimpleSupercuspidalPlace
open SymplecticTransfer SimpleTraceFormula SimpleTraceFormula.SimpleSupercuspidal
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} {r : ℝ} [V : Val (Fv F v) n r]
theorem vec_tr (hn0 : 0 < n) {H γ : GLv (Fin n) v} {ξ : Fin n → Fv F v} (hH : H.val = cyc (γ.val - 1) ξ)
    (k : GLv (Fin n) v) : ξ ᵥ* (H⁻¹ * k).val = k.val ⟨0, hn0⟩ := by
  have e : H.val * (H⁻¹ * k).val = k.val := by rw [Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul]
  have e0 : H.val ⟨0, hn0⟩ = ξ := by
    rw [hH]
    change ξ ᵥ* (γ.val - 1) ^ 0 = ξ
    simp
  funext j
  conv_rhs => rw [← e, mul_apply]
  simp only [e0]
  rfl
theorem oI_inv_mul_eq_det_norm_mul (hn0 : 0 < n) {H γ : GLv (Fin n) v} {ξ : Fin n → Fv F v} (hH : H.val = cyc (γ.val - 1) ξ)
    (f : GLv (Fin n) v → ℂ) (Φ : (Fin n → Fv F v) → ℂ) (s : ℂ) (k : GLv (Fin n) v) :
    oI f Φ γ ξ s (H⁻¹ * k) = ((‖H.val.det‖⁻¹ : ℝ) : ℂ) ^ s *
      (f (k⁻¹ * (H * γ * H⁻¹) * k) * Φ (k.val ⟨0, hn0⟩) * ((‖k.val.det‖ : ℝ) : ℂ) ^ s) := by
  unfold oI
  have e1 : (H⁻¹ * k)⁻¹ * γ * (H⁻¹ * k) = k⁻¹ * (H * γ * H⁻¹) * k := by group
  have e2 : ‖(H⁻¹).val.det‖ = ‖H.val.det‖⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← norm_mul, ← det_mul, Units.inv_mul, det_one, norm_one]
  rw [e1, vec_tr hn0 hH, Units.val_mul, det_mul, norm_mul, e2, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (by positivity) (norm_nonneg _)]
  ring
theorem cpow_lim (a : ℂ) {d : ℝ} (h0 : 0 < d) (h1 : d < 1) :
    Tendsto (fun s : ℝ => a * (d : ℂ) ^ (s : ℂ)) atTop (𝓝 0) := by
  have e : ∀ s : ℝ, (d : ℂ) ^ (s : ℂ) = ((d ^ s : ℝ) : ℂ) := fun s => (Complex.ofReal_cpow h0.le s).symm
  simp only [e]
  have := tendsto_rpow_atTop_of_base_lt_one d (by linarith) h1
  have h2 := ((Complex.continuous_ofReal.tendsto 0).comp this).const_mul a
  simpa using h2
theorem cpow_le {d : ℝ} (h0 : 0 < d) (h1 : d ≤ 1) {s : ℝ} (hs : 1 ≤ s) : ‖(d : ℂ) ^ (s : ℂ)‖ ≤ ‖(d : ℂ) ^ (1 : ℂ)‖ := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos h0, Complex.norm_cpow_eq_rpow_re_of_pos h0]
  simpa using Real.rpow_le_rpow_of_exponent_ge h0 h1 hs
theorem det_pos (k : GLv (Fin n) v) : 0 < ‖k.val.det‖ := norm_pos_iff.2 fun c => by
  have := congrArg det (Units.mul_inv k)
  rw [det_mul, c, zero_mul, det_one] at this
  exact zero_ne_one this
variable [MeasurableSpace (GLv (Fin n) v)] [LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) [IsTwoSidedHaarMeasure μ]
variable (hn : 2 ≤ n) (D : Dat (Fv F v) n r)
include hn in
theorem core {t : SimpleSupercuspidalType v n} (hJ : t.J = J (Fv F v) n r) (hχ : t.χ = D.χ)
    {γ : GLv (Fin n) v} {ξ : Fin n → Fv F v} (hs : DedekindConjecture.Spl γ) (hd : (cyc γ.val ξ).det ≠ 0)
    (hI : ∀ s : ℂ, 0 < s.re → Integrable (oI (t.f 0) (integralVectorIndicator n v) γ ξ s) μ) :
    ∃ s : ℂ, 0 < s.re ∧ ∫ x, oI (t.f 0) (integralVectorIndicator n v) γ ξ s x ∂μ ≠ 0 := by
  have hn0 : 0 < n := by omega
  obtain ⟨H, hH, hc, hdet⟩ := ex_comp (r := r) hn hs hd
  by_contra hne
  push Not at hne
  generalize hg : H * γ * H⁻¹ = g at hc hdet
  let Ψ : GLv (Fin n) v → ℂ := fun k => t.f 0 (k⁻¹ * g * k) * integralVectorIndicator n v (k.val ⟨0, hn0⟩)
  let G : ℂ → GLv (Fin n) v → ℂ := fun s k => Ψ k * ((‖k.val.det‖ : ℝ) : ℂ) ^ s
  have hA : (0 : ℝ) < ‖H.val.det‖⁻¹ := inv_pos.2 (det_pos H)
  have cs : ∀ s : ℂ, ((‖H.val.det‖⁻¹ : ℝ) : ℂ) ^ s ≠ 0 := fun s => by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun c => (Complex.ofReal_ne_zero.2 hA.ne') c.1
  have tr : ∀ s k, oI (t.f 0) (integralVectorIndicator n v) γ ξ s (H⁻¹ * k) = ((‖H.val.det‖⁻¹ : ℝ) : ℂ) ^ s * G s k := fun s k => by
    rw [oI_inv_mul_eq_det_norm_mul hn0 hH, hg]
  have Gint : ∀ s : ℂ, 0 < s.re → Integrable (G s) μ := fun s h => by
    have := ((hI s h).comp_mul_left H⁻¹).const_mul (((‖H.val.det‖⁻¹ : ℝ) : ℂ) ^ s)⁻¹
    refine this.congr (ae_of_all _ fun k => ?_)
    simp only [tr]
    rw [inv_mul_cancel_left₀ (cs s)]
  have Gz : ∀ s : ℂ, 0 < s.re → ∫ k, G s k ∂μ = 0 := fun s h => by
    have := hne s h
    rw [← integral_mul_left_eq_self _ H⁻¹] at this
    simp only [tr] at this
    rw [integral_const_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (cs s)
  have hf : ∀ x, t.f 0 x ≠ 0 → x ∈ J (Fv F v) n r := fun x h => by
    by_contra c
    exact h (by rw [f_eq D hJ hχ, if_neg c])
  have hΦ : ∀ x, integralVectorIndicator n v x ≠ 0 → ‖x‖ ≤ 1 := fun x h => by
    by_contra c
    exact h (by simp [integralVectorIndicator, c])
  have hsup : ∀ k, Ψ k ≠ 0 → IsIntegralMatrix₃ v k.val ∧ integralVectorIndicator n v (k.val ⟨0, hn0⟩) = 1 := fun k h => by
    have h1 := hf _ (left_ne_zero_of_mul h)
    have h2 := hΦ _ (right_ne_zero_of_mul h)
    refine ⟨int_k hn0 hc (I_integralGLSubgroup h1.1) fun j => (norm_le_pi_norm _ j).trans h2, by simp [integralVectorIndicator, h2]⟩
  have hKΦ : ∀ k ∈ IntegralGLSubgroup v (Fin n), integralVectorIndicator n v (k.val ⟨0, hn0⟩) = 1 := fun k h => by
    have : ‖k.val ⟨0, hn0⟩‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (mem_integralGLSubgroup.1 h).1 _ j
    simp [integralVectorIndicator, this]
  let L : GLv (Fin n) v → ℂ := (IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v)).indicator fun k => t.f 0 (k⁻¹ * g * k)
  have lim : ∀ k, Tendsto (fun s : ℝ => G s k) atTop (𝓝 (L k)) := fun k => by
    by_cases h : Ψ k = 0
    · have : L k = 0 := by
        by_cases hk : k ∈ IntegralGLSubgroup v (Fin n)
        · simp only [L, Set.indicator_of_mem (show k ∈ (IntegralGLSubgroup v (Fin n) : Set _) from hk)]
          simpa [Ψ, hKΦ k hk] using h
        · simp only [L, Set.indicator_of_notMem (show k ∉ (IntegralGLSubgroup v (Fin n) : Set _) from hk)]
      simp only [G, h, zero_mul, this]
      exact tendsto_const_nhds
    · obtain ⟨h1, h2⟩ := hsup k h
      rcases h1.det.lt_or_eq with h3 | h3
      · have : L k = 0 := by
          have hk : k ∉ IntegralGLSubgroup v (Fin n) := fun c => h3.ne (norm_det_integralGLSubgroup c)
          simp only [L, Set.indicator_of_notMem (show k ∉ (IntegralGLSubgroup v (Fin n) : Set _) from hk)]
        rw [this]
        exact cpow_lim _ (det_pos k) h3
      · have hk : k ∈ IntegralGLSubgroup v (Fin n) := mem_integralGL_iff_norm_det.2 ⟨h1, h3⟩
        have : L k = Ψ k := by
          simp only [L, Set.indicator_of_mem (show k ∈ (IntegralGLSubgroup v (Fin n) : Set _) from hk), Ψ, h2, mul_one]
        rw [this]
        simp only [G, h3, Complex.ofReal_one, Complex.one_cpow, mul_one]
        exact tendsto_const_nhds
  have T := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop) (F := fun s : ℝ => G s) (f := L)
    (fun k => ‖G 1 k‖)
    ((eventually_gt_atTop (0 : ℝ)).mono fun s h => (Gint s (by simpa using h)).aestronglyMeasurable)
    ((eventually_ge_atTop (1 : ℝ)).mono fun s h => ae_of_all _ fun k => by
      by_cases h0 : Ψ k = 0
      · simp [G, h0]
      · simp only [G, norm_mul]
        exact mul_le_mul_of_nonneg_left (cpow_le (det_pos k) (hsup k h0).1.det h) (norm_nonneg _))
    (Gint 1 (by simp)).norm (ae_of_all _ lim)
  have Z : ∫ k, L k ∂μ = 0 := by
    refine tendsto_nhds_unique T ?_
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun s h => (Gz s (by simpa using h)).symm)
  exact conjugationAverage_ne_zero hn D μ hJ hχ hc hdet Z
end DedekindConjecture.SimpleSupercuspidalPlace
end
end
