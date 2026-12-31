import Functoriality.SmallRank.AutomorphicForms.ArchimedeanComponent.CoefficientMaps
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Nat ContDiff Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace KFiniteVectors.HarishChandraIrreducibility
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.GlobalFlathSymplectic LocalHarmonicAnalysis.NumberFieldFlath
variable {n : ℕ}
def G0 (n : ℕ) : Subgroup (GL (Fin n) ℝ) := Subgroup.closure (range fun X => matrixExpGL X 1)
instance : (G0 n).Normal := ⟨fun a ha g => by
  induction ha using Subgroup.closure_induction with
  | mem x h => obtain ⟨X, rfl⟩ := h; exact Subgroup.subset_closure ⟨_, expG_conj X g 1⟩
  | one => simp
  | mul x y _ _ a b => simpa [mul_assoc] using mul_mem a b
  | inv x _ a => simpa [mul_assoc] using inv_mem a⟩
variable (σ : URep (GL (Fin n) ℝ))
theorem smooth_of_eq_integral_test_function [MeasurableSpace (GL (Fin n) ℝ)] [BorelSpace (GL (Fin n) ℝ)] (μ : Measure (GL (Fin n) ℝ))
    [μ.IsHaarMeasure] {α c : GL (Fin n) ℝ → ℂ} {a : (Fin n × RealBasisIndex ℝ → Fin n × RealBasisIndex ℝ → ℝ) → ℂ} (a1 : ContDiff ℝ ∞ a)
    (a2 : ∀ g, α g = a (rl g.val)) (a3 : HasCompactSupport α) (hc : Continuous c)
    (a4 : ∀ y, c y = ∫ x, α x * c (y * x) ∂μ) : SmoothG c := by
  classical
  let G : (Fin n → Fin n → ℝ) → GL (Fin n) ℝ := fun x => if h : (of x).det ≠ 0 then .mkOfDetNeZero _ h else 1
  have Ge : ∀ g, G (ent g) = g := fun g => (dif_pos (ent_mem g)).trans (Units.ext rfl)
  refine ⟨fun x => c (G x), fun x hx => ContDiffAt.contDiffWithinAt ?_, fun g => congrArg c (Ge g).symm⟩
  obtain ⟨N, n1, n2⟩ := exists_compact_mem_nhds (G x)
  have cΩ : IsCompact (N * tsupport α) := n1.mul a3.isCompact
  let Lg : GL (Fin n) ℝ → (Fin n → Fin n → ℝ) →L[ℝ] (Fin n → Fin n → ℝ) := fun g => LinearMap.toContinuousLinearMap
    { toFun := fun Y i j => (Matrix.of Y * g.val) i j
      map_add' := fun _ _ => Matrix.add_mul _ _ _
      map_smul' := fun c x => Matrix.smul_mul c (Matrix.of x) g.val }
  have cL : Continuous Lg := continuous_clm_apply.2 fun Y =>
    Continuous.matrix_mul (A := fun _ => Matrix.of Y) continuous_const Units.continuous_val
  have sm := contDiff_infty.2 fun m => par_smooth μ cΩ cL m (a := fun Y => a (rlC Y))
    (c := c) (a1.comp (rlC (𝕜 := ℝ) (n := n)).contDiff) hc
  have iv : ContDiffAt ℝ ∞ (fun x : Fin n → Fin n → ℝ => fun i j => (of x)⁻¹ i j) x := contDiffAt_pi.2 fun i =>
    contDiffAt_pi.2 fun j => by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
      refine (contDiff_det_matrixOf.contDiffAt.inv hx).mul (contDiff_det_of_entries fun a b => ?_).contDiffAt
      simp only [updateRow_apply, of_apply]; split_ifs <;> fun_prop
  refine (sm.contDiffAt.comp x iv).congr_of_eventuallyEq ?_
  have cG : ContinuousAt G x := val_emb.isInducing.continuousAt_iff.2 (continuousAt_id.congr
    (Eventually.mono (isOpen_invertibleMatrixSet.mem_nhds hx) fun y hy => by simp only [G, Function.comp, dif_pos hy]; rfl))
  filter_upwards [cG.preimage_mem_nhds n2, isOpen_invertibleMatrixSet.mem_nhds hx] with y h1 h2
  have e : ∀ g, a (rlC (Lg g fun i j => (of y)⁻¹ i j)) = α ((G y)⁻¹ * g) := fun g => by
    rw [a2]; simp only [G, dif_pos (show (of y).det ≠ 0 from h2)]
    show a (rl ((of y)⁻¹ * g.val)) = a (rl _)
    congr 2; simp
  simp only [Function.comp, e]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => ?_, ← integral_mul_left_eq_self _ (G y), a4]
  · simp
  · rw [image_eq_zero_of_notMem_tsupport fun h => hg (mem_mul.2 ⟨_, h1, _, h, by simp⟩), zero_mul]
end KFiniteVectors.HarishChandraIrreducibility
