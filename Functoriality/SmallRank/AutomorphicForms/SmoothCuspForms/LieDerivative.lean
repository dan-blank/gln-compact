import Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
open NumberField Matrix MeasureTheory Filter Topology Set NormedSpace
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.S1
open AutomorphicRepresentationsGL RankinSelbergTheory.A1
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {φ : G K n → ℂ}
def eX (X : ArchimedeanMatrixAlgebra₂ K n) (t : ℝ) : ArchimedeanGL₃ K n := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).ex ⟨X, Submodule.mem_top⟩ t
theorem rI_eX_eq_exp_smul (X : ArchimedeanMatrixAlgebra₂ K n) (t : ℝ) : rI (eX X t) = exp (t • X) := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).r_ex _ t
theorem eX_zero (X : ArchimedeanMatrixAlgebra₂ K n) : eX X 0 = 1 := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) n).ex_zero _
def dX (X : ArchimedeanMatrixAlgebra₂ K n) (φ : G K n → ℂ) (g : G K n) : ℂ := fderiv ℝ (lc φ g) 1 X
theorem one_le_inf : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
theorem lc_mul (φ : G K n → ℂ) (g : G K n) (h : ArchimedeanGL₃ K n) {N} (hN : N ∈ range rI) :
    lc φ (g * (h, 1)) N = lc φ g (rI h * N) := by
  obtain ⟨y, rfl⟩ := hN
  rw [← map_mul, localChart_matrixRealisation, localChart_matrixRealisation]; congr 1; ext <;> simp [mul_assoc]
theorem lieDerivative_mul_arch (hs : Sm φ) (X : ArchimedeanMatrixAlgebra₂ K n) (g : G K n) (h : ArchimedeanGL₃ K n) :
    dX X φ (g * (h, 1)) = fderiv ℝ (lc φ g) (rI h) (rI h * X) := by
  have e : lc φ (g * (h, 1)) =ᶠ[𝓝 1] fun N => lc φ g (ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI h) N) :=
    mem_of_superset (isOpen_range_rI.mem_nhds one_mem_range_matrixRealisation) fun N hN => lc_mul φ g h hN
  have d := (Sm.at hs g h).differentiableAt one_le_inf
  rw [show rI h = ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI h) 1 by simp] at d
  have hd := (HasFDerivAt.comp (1 : ArchimedeanMatrixAlgebra₂ K n) d.hasFDerivAt
    (ContinuousLinearMap.mul ℝ (ArchimedeanMatrixAlgebra₂ K n) (rI h)).hasFDerivAt).congr_of_eventuallyEq e
  unfold dX
  refine (congrArg (fun L : ArchimedeanMatrixAlgebra₂ K n →L[ℝ] ℂ => L X) hd.fderiv).trans ?_
  simp only [ContinuousLinearMap.mul_apply', mul_one]; rfl
theorem hasDerivAt_lieDerivative (hs : Sm φ) (X : ArchimedeanMatrixAlgebra₂ K n) (g : G K n) (t : ℝ) :
    HasDerivAt (fun s => φ (g * (eX X s, 1))) (dX X φ (g * (eX X t, 1))) t := by
  rw [lieDerivative_mul_arch hs, rI_eX_eq_exp_smul]
  have d := ((Sm.at hs g (eX X t)).differentiableAt one_le_inf).hasFDerivAt
  rw [rI_eX_eq_exp_smul] at d
  refine (d.comp_hasDerivAt t (hasDerivAt_exp_smul_const X t)).congr_of_eventuallyEq (.of_forall fun s => ?_)
  show φ (g * (eX X s, 1)) = lc φ g (exp (s • X))
  rw [← rI_eX_eq_exp_smul, localChart_matrixRealisation]
theorem lc_fix {U : Subgroup (GF K n)} (hf : Fix U φ) {u} (hu : u ∈ U) (g : G K n) : lc φ (g * (1, u)) = lc φ g := by
  funext M; simp only [lc]; rw [← hf u hu (g * (uI M, 1))]; congr 1; ext <;> simp [mul_assoc]
theorem fix_dX {U : Subgroup (GF K n)} (hf : Fix U φ) (X : ArchimedeanMatrixAlgebra₂ K n) : Fix U (dX X φ) := fun u hu g => by
  simp only [dX, lc_fix hf hu g]
theorem inf_succ : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact le_of_eq rfl
theorem smooth_lieDerivative (hs : Sm φ) (X : ArchimedeanMatrixAlgebra₂ K n) : Sm (dX X φ) := fun g => by
  have c := ((hs g).fderiv_of_isOpen isOpen_range_rI inf_succ).clm_apply (contDiffOn_id.mul (contDiffOn_const (c := X)))
  refine c.congr ?_
  rintro _ ⟨h, rfl⟩
  rw [localChart_matrixRealisation, lieDerivative_mul_arch hs]; rfl
end RankinSelbergTheory.S1
