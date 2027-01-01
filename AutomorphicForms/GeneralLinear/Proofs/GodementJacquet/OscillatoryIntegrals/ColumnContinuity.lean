import AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.RealInducedVectors.CutoffIntegrability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.OscillatoryIntegralSmoothness
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet
open GeneralLinearForms.GodementJacquet.ConvolutionRealPlace (un toUnit_val_of_isUnit continuousOn_toUnit isOpen_U ent_le exists_one_le_entryBound₂ smooth_zero_function wd_cons wd_smul smooth_smul_function smooth_wordDeriv_forall cont_wd)

variable {n : ℕ}

theorem wd_append (w' w : List (Fin n × Fin n)) (Φ : GL (Fin n) ℝ → ℂ) : wd (w' ++ w) Φ = wd w' (wd w Φ) := by
  simp only [wd, List.foldr_append]

theorem continuous_smul_of_tsupport_subset {X E' : Type} [TopologicalSpace X] [NormedAddCommGroup E'] [NormedSpace ℂ E'] {β : X → ℂ}
    (hβ : Continuous β) {U : Set X} (hU : IsOpen U) (hs : tsupport β ⊆ U) {G : X → E'} (hG : ContinuousOn G U) :
    Continuous fun x => β x • G x := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x ∈ tsupport β
  · exact hβ.continuousAt.smul (hG.continuousAt (hU.mem_nhds (hs hx)))
  · have h0 : β =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    have : (fun x => β x • G x) =ᶠ[𝓝 x] fun _ => (0 : E') := h0.mono fun y hy => by simp [hy]
    exact (continuousAt_const (y := (0 : E'))).congr this.symm

theorem exists_bn_of_isCompact {S : Set (GL (Fin n) ℝ)} (hS : IsCompact S) : ∃ C, 1 ≤ C ∧ ∀ g ∈ S, HasEntriesBoundedBy C g := by
  set f : GL (Fin n) ℝ → ℝ := fun g => ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖)
  have hf : Continuous f := by
    have h1 : Continuous fun g : GL (Fin n) ℝ => g.val := Units.continuous_val
    have h2 : Continuous fun g : GL (Fin n) ℝ => g.inv := Units.continuous_coe_inv
    exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (h1.matrix_elem a b).norm.add (h2.matrix_elem a b).norm
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨1 + max M 0, by linarith [le_max_right M 0], fun g hg a b => ?_⟩
  · have hfg : f g ≤ M := (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hM g hg)
    have := ent_le (fun a b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity) a b
    constructor <;> linarith [norm_nonneg (g.val a b), norm_nonneg (g.inv a b), le_max_left M 0]

end GeneralLinearForms.GodementJacquet.OscillatoryIntegralSmoothness
