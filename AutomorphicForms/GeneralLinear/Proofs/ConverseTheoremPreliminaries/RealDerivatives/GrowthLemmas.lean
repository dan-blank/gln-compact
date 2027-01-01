import AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.WhittakerGauges

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.PolynomialBoundProducts
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {n : ℕ}

theorem wd_cons (p : Fin n × Fin n) (w : List (Fin n × Fin n)) (f : GL (Fin n) ℝ → ℂ) :
    wd (p :: w) f = wd [p] (wd w f) := rfl

theorem smooth_wordDeriv_of_smooth (h1 : St_r1) (f : GL (Fin n) ℝ → ℂ) (hf : IsSmoothOnRealGroup f) (w : List (Fin n × Fin n)) : IsSmoothOnRealGroup (wd w f) := by
  induction w with
  | nil => exact hf
  | cons p w ih => rw [wd_cons]; exact ((h1 n _ ih).2.2.2.1 p).1

theorem smooth_zero₃ : IsSmoothOnRealGroup (0 : GL (Fin n) ℝ → ℂ) := fun _ => ⟨fun _ => 0, contDiffOn_const, fun _ => rfl⟩

theorem wd_zero (h1 : St_r1) (w : List (Fin n × Fin n)) : wd w (0 : GL (Fin n) ℝ → ℂ) = 0 := by
  have := ((h1 n 0 smooth_zero₃).2.2.1 0 1 smooth_zero₃).2 w
  simp only [one_smul, add_zero] at this
  simpa using this

theorem wd_sum (h1 : St_r1) {ι : Type} (s : Finset ι) (a : ι → ℂ) (h : ι → GL (Fin n) ℝ → ℂ) (hs : ∀ i, IsSmoothOnRealGroup (h i)) :
    IsSmoothOnRealGroup (∑ i ∈ s, a i • h i) ∧ ∀ w, wd w (∑ i ∈ s, a i • h i) = ∑ i ∈ s, a i • wd w (h i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨smooth_zero₃, wd_zero h1⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have := (h1 n (h i) (hs i)).2.2.1 _ (a i) ih.1
    refine ⟨this.1, fun w => ?_⟩
    rw [this.2 w, ih.2 w, Finset.sum_insert hi]

theorem exB (h1 : St_r1) (h2 : St_r2) (N : ℕ) (f : GL (Fin n) ℝ → ℂ) (hf : IsSmoothOnRealGroup f) : ∃ B, HasOrthogonalDerivativeBound N f B := by
  have hb : ∀ w : List (Fin n × Fin n), ∃ B : ℝ, ∀ x, transposeInverse₃ x = x → ‖wd w f x‖ ≤ B := fun w => by
    obtain ⟨B, hB⟩ := (h2 n).1.exists_bound_of_continuousOn (h1 n _ (smooth_wordDeriv_of_smooth h1 f hf w)).1.continuousOn
    exact ⟨B, fun x hx => hB x hx⟩
  choose B hB using hb
  have hfin : {w : List (Fin n × Fin n) | w.length ≤ N}.Finite := List.finite_length_le _ N
  refine ⟨∑ w ∈ hfin.toFinset, |B w|, fun w hw x hx => ?_⟩
  refine ((hB w x hx).trans (le_abs_self _)).trans ?_
  exact Finset.single_le_sum (f := fun w => |B w|) (fun _ _ => abs_nonneg _) (hfin.mem_toFinset.2 hw)

end GeneralLinearForms.Proofs₂.PolynomialBoundProducts
