module

public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime
import AbcConjecture.Foundations.Places.MergeDefects
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Lift
open HCone

section Data
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

def threeNodeData (hc : Function.Injective fun i => ((n3 i : ℤ) : K)) (z : Fin 3 → M.F) (ρ : ℕ)
    (h : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) ρ) : HarderNarasimhan.Data M 3 where
  g v := HarderNarasimhan.nodeMat (((n3 v : ℤ) : K) : OnePoint K)
  det _ := nodeMat_det _
  apart := nodeMat_apart hc
  z := z
  R _ := ρ
  int := h

variable {hc : Function.Injective fun i => ((n3 i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) ρ}
theorem threeNodeData_range : (threeNodeData hc z ρ h).RR = 3 * ρ := by simp [HarderNarasimhan.Data.RR, threeNodeData]
def gz3 (v : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(n3 v : ℤ); 0, 1]
theorem threeNodeData_matrix (v : Fin 3) : (threeNodeData hc z ρ h).g v = intCastMatrix₂ K (gz3 v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [threeNodeData, nodeMat_coe, gz3]
theorem supNorm_threeNodeMatrix_le (v : Fin 3) : supNorm (gz3 v) ≤ 3 := by
  refine Finset.sup_le fun ⟨i, j⟩ _ => ?_
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [gz3, n3]
theorem six_ne_zero : ((((6 : ℤ) : K), ((1 : ℤ) : K)) : K × K) ≠ 0 := fun e => by
  simpa using congrArg Prod.snd e
theorem threeNodeData_off_six (h6 : ∀ v, ((6 - n3 v : ℤ) : K) ≠ 0) : (threeNodeData hc z ρ h).Off (((6 : ℤ) : K), ((1 : ℤ) : K)) :=
  ⟨six_ne_zero, fun v => by simpa [HarderNarasimhan.Data.lin, threeNodeData, nodeMat_coe, sub_eq_add_neg] using h6 v⟩
theorem inRange_of_intLab {y : M.F} (h : HarderNarasimhan.IsIntegerLabel y ρ) : InRange y ρ := (mesh_iff_intLab.2 h).2

theorem nrm_fib_le [Infinite K] (hM : M.mass = 1) {p : K × K} (hp : p ≠ 0) :
    nrm ((threeNodeData hc z ρ h).hn.fib p) ≤ ∑ v, nrm (z v) := by
  let D₀ := threeNodeData hc (fun _ => (0 : M.F)) 0 fun _ => HarderNarasimhan.IsIntegerLabel.zero
  have zero : nrm (D₀.hn.fib p) ≤ 0 := by
    have := ((inRange_of_intLab (D₀.intLab_fib hp)).nrm_le hM).1
    rwa [threeNodeData_range, mul_zero, Nat.cast_zero] at this
  have h4 := HarderNarasimhan.dist_harderNarasimhan_fiber_le (threeNodeData hc z ρ h) D₀ rfl p hp
  rwa [nrm_eq_zero.1 (zero.antisymm (nrm_nonneg _))] at h4
end Data

theorem dist_center_self_eq_abs_mean {L : Type*} [RkLat L] (hL : mass L = 1) (x : Fil L) : dist x.ctr x = |x.mean| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), Fil.dist_sq_eq_dist_centered_sq_add hL, Fil.centered_centered hL, Fil.mean_centered hL, sq_abs]
  simp

variable {A : Arith} {d : Degree A} {C : ℝ} {C₀ : ℕ}

theorem reduction_center₂ (P) (y : A.M.F) : A.reduceFiltration P y.ctr = (A.reduceFiltration P y).ctr := by
  rw [Fil.ctr, Fil.ctr, Arith.reduceFil_addConst, Arith.reduceFil_mean]

theorem threeNodes_injective_rat : Function.Injective fun i => ((n3 i : ℤ) : ℚ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [n3]
theorem six_off_rat (v : Fin 3) : ((6 - n3 v : ℤ) : ℚ) ≠ 0 := by fin_cases v <;> norm_num [n3]
theorem six_off_mod (P : Nat.Primes) (hP : 7 ≤ P.1) (v : Fin 3) : ((6 - n3 v : ℤ) : Kbar P) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff _ P.1]
  refine fun h => absurd (Int.le_of_dvd ?_ h) ?_ <;> fin_cases v <;> simp [n3] <;> omega

def integralDataThreeNodes (z : Fin 3 → A.M.F) (ρ : ℕ) (h : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) ρ) (fin : ∀ v, A.Fin' (z v)) : Arith.IntegerNodeData A 3 :=
  ⟨threeNodeData threeNodes_injective_rat z ρ h, gz3, threeNodeData_matrix, fun v => by simp [gz3], fin, 3, supNorm_threeNodeMatrix_le⟩

section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) ρ) (fin : ∀ v, A.Fin' (z v))
theorem integralDataThreeNodes_RR : (integralDataThreeNodes z ρ h fin).RR = 3 * ρ := threeNodeData_range (hc := threeNodes_injective_rat)
theorem integralDataThreeNodes_off : (integralDataThreeNodes z ρ h fin).Off (qq (6, 1)) := threeNodeData_off_six (hc := threeNodes_injective_rat) six_off_rat
theorem six_exact : InRange ((integralDataThreeNodes z ρ h fin).fib (qq (6, 1))) (3 * ρ : ℕ) ∧
    ((integralDataThreeNodes z ρ h fin).fib (qq (6, 1))).mean = ∑ v, (z v).mean ∧
    nrm ((integralDataThreeNodes z ρ h fin).fib (qq (6, 1))) ≤ ∑ v, nrm (z v) := by
  have off := integralDataThreeNodes_off h fin
  rw [← HarderNarasimhan.Data.hnCurve_fiber_of_off _ off, ← integralDataThreeNodes_RR h fin]
  exact ⟨inRange_of_intLab (HarderNarasimhan.Data.intLab_fib _ off.1), HarderNarasimhan.Data.mean_fib _ off.1,
    nrm_fib_le (hc := threeNodes_injective_rat) A.mass off.1⟩
end Exact

theorem D_six (hA : HeightLaws d C) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) ρ) (fin : ∀ v, A.Fin' (z v))
    {r : ℝ} (h1 : 1 ≤ r) (hr : (3 * ρ : ℕ) ≤ r) :
    d.D ((integralDataThreeNodes z ρ h fin).fib (qq (6, 1))) ≤ ∑ v, d.D (z v) + (6 + 6 * C) * r ^ 3 := by
  have F0 := hA.fiberHeight (integralDataThreeNodes z ρ h fin) (6, 1) isCoprime_one_right (integralDataThreeNodes_off h fin)
  have hC := hA.nonneg
  have ht6 : ht (6, 1) ≤ 6 * r := by
    have : ht (6, 1) ≤ 6 := by simpa [ht] using Real.log_le_self (x := 6) (by norm_num)
    linarith
  have log : Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ 6 * r := by
    refine (Real.log_le_self (by positivity)).trans ?_
    push_cast at hr ⊢
    linarith
  rw [integralDataThreeNodes_RR] at F0
  refine F0.trans ?_
  have a₁ : ((3 * ρ : ℕ) : ℝ) ^ 2 * ht (6, 1) ≤ r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left ht6 (sq_nonneg _)).trans (by gcongr)
  have a₂ : C * ((3 * ρ : ℕ) : ℝ) ^ 2 * Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ C * r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left log (by positivity)).trans (by gcongr)
  change ∑ v, d.D (z v) + _ + C * _ * Real.log (2 * ((3 : ℕ) : ℝ) * _) ≤ _
  linarith

theorem exists_red_six (P : Nat.Primes) (hP : 7 ≤ P.1) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, HarderNarasimhan.IsIntegerLabel (z v) ρ)
    (fin : ∀ v, A.Fin' (z v)) : ∃ E' : HarderNarasimhan.Data (A.res P).M 3, (integralDataThreeNodes z ρ h fin).IsRed P E' ∧
      E'.Off ((6 : ℤ), (1 : ℤ)) ∧ E'.fib ((6 : ℤ), (1 : ℤ)) =
        hZ (K := AlgebraicClosure (ZMod P)) P (fun v => (n3 v : ℤ)) (fun v => A.reduceFiltration P (z v)) 6 := by
  let E' := threeNodeData (threeNodes_injective_algebraicClosure hP) (fun v => A.reduceFiltration P (z v)) ρ fun v => Arith.isIntegerLabel_reduceFil P (h v)
  have off : E'.Off ((6 : ℤ), (1 : ℤ)) := threeNodeData_off_six (six_off_mod P hP)
  refine ⟨E', ⟨threeNodeData_matrix, fun _ => rfl, rfl⟩, off, ?_⟩
  rw [← E'.hnCurve_fiber_of_off off, Int.cast_one]
  exact (integerNodeFiber_eq_fib P (threeNodes_injective_algebraicClosure hP) (A.res P).mass E' (fun _ => rfl) 6).symm

end AbcFoundations.JetTheory.Lift
