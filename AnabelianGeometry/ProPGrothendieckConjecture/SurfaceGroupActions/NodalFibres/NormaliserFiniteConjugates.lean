import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HyperbolicCurveGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main

noncomputable section
namespace ProPGrothendieck.NodalFibres
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups IsPadicPower₄)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open scoped Pointwise Matrix
theorem markedSystem_comp {p : ℕ} [Fact p.Prime] {F F' : Type} [Group F] [TopologicalSpace F] [Group F'] [TopologicalSpace F'] (ψ : F ≃* F') (c1 : Continuous ψ) (c2 : Continuous ψ.symm)
    {g n : ℕ} {α β : Fin g → F} {x : Fin n → F} (h : CuspedSurfaceGroupWeights.MarkSys p α β x) : CuspedSurfaceGroupWeights.MarkSys p (ψ ∘ α) (ψ ∘ β) (ψ ∘ x) := by
  refine ⟨h.1, h.2.1, ?_, fun P _ _ hP a b ξ e => ?_⟩
  · have := congrArg ψ h.2.2.1
    simpa only [CuspedSurfaceGroupWeights.rel, map_mul, map_list_prod, List.map_ofFn, Function.comp_def, map_inv, map_one] using this
  · obtain ⟨t, ⟨t1, t2, t3, t4⟩, u⟩ := h.2.2.2 P hP a b ξ e
    refine ⟨t.comp ψ.symm.toMonoidHom, ⟨t1.comp_continuous c2, by simpa using t2, by simpa using t3, by simpa using t4⟩, fun s ⟨s1, s2, s3, s4⟩ => ?_⟩
    rw [← u (s.comp ψ.toMonoidHom) ⟨s1.comp_continuous c1, s2, s3, s4⟩]
    ext z; simp
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y)
theorem isOpen_of_isClosed_of_finite_cosets {E I : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Finite I] (H : Subgroup E) (h : IsClosed (H : Set E)) (z : E → I) (hz : ∀ a b, z a = z b → a⁻¹ * b ∈ H) : IsOpen (H : Set E) := by
  have : Finite (E ⧸ H) := Finite.of_injective (fun w => z w.out) fun a b e => by
    rw [← a.out_eq, ← b.out_eq]; exact QuotientGroup.eq.2 (hz _ _ e)
  have := Subgroup.finiteIndex_of_finite_quotient (H := H)
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ h
end
end ProPGrothendieck.NodalFibres
