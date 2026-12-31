import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise Matrix

theorem ns_top_of_ns {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {A : Subgroup Z.E} (h : Z.HasNoStableCyclicClass A) : Z.HasNoStableCyclicClass ⊤ :=
  fun x hx ⟨U, hU⟩ => h x hx ⟨U, fun e _ he => hU e trivial he⟩
theorem nr_of_forall_mem {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {A : Subgroup Z.E} {R : Z.E → Prop} (h : ∀ e ∈ A, R e) : Z.HoldsNearOne A R :=
  ⟨⊤, fun e he _ => h e he⟩
theorem we_ns_h2_de_of_n1_lo_cw (n1 : N1) (lo : DecompositionLocalConj) (cw : CurveFibreWeights) : ForAllBaseExtensionNormalForms fun _ _ _ Z W _ o _ _ _ _ _ _ =>
    ∀ V ∈ W.P, o V → Z.HasWeightsZeroOne₂ (W.De V) ∧ Z.HasNoStableCyclicClass (W.De V) ∧ ∀ e ∈ W.De V, Z.H2 e :=
  fun p _ Y Z W K _ _ _ _ _ F D π a b c d e f g V hV o => cw p Y Z _ (lo p Y Z W V hV).1 ((n1 p Y Z W K F D π a b c d e f g).1 V hV o)

theorem lb_F1 : N0 → N1 → N2 → DecompositionLocalConj → CurveFibreWeights → F1 := fun n0 n1 n2 lo cw =>
  n0 (fun _ _ _ _ _ _ _ _ _ o w n _ _ _ _ => o → w ∧ n) fun p _ Y Z W K _ _ _ _ _ F D π a b c d e f g ⟨V, hV, o⟩ =>
    have H := we_ns_h2_de_of_n1_lo_cw n1 lo cw p Y Z W K F D π a b c d e f g V hV o
    ⟨⟨V, hV, (n2 p Y Z W K F D π a b c d e f g V).2 H.1⟩, (n1 p Y Z W K F D π a b c d e f g).2.2.1.2 (ns_top_of_ns H.2.1)⟩

end ProPGrothendieck.SurfaceActionWeightCriterion
