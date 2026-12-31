import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.NodalInstances.MarkedExtensionsWithNode
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MarkedExtensionRigidity.GeneratorAtInfinity

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (MarkedSurfaceExtensionHypotheses Nod Can WeightAndNoNodeAtSmallLevels)
open AbsoluteGrothendieck.NodalDataConverse.In (lineCurveNatPoints in_u lineCurveNatPoints_par lineCurveNatPoints_valid_genus_zero in_sh in_v1 in_v2 oneVertex_nodalShape_valid twoVertex_nodalShape_valid)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem in_inst : ExistsCompleteCurveInstance p := by
  intro Γ k n S h θ hg hθ
  let f : GraphFlag k n → ℕ := fun b => (Fintype.equivFin (GraphFlag k n) b).1
  have hf : Function.Injective f := Fin.val_injective.comp (Fintype.equivFin _).injective
  refine ⟨⟨fun v => lineCurveNatPoints Γ fun b : S.Fa v => f b.1, h, fun _ b => in_u (f b.1 : Qb p), θ⟩,
    ⟨fun v => ?_, fun e => ⟨lineCurveNatPoints_par Γ _ _, lineCurveNatPoints_par Γ _ _, hθ e⟩⟩, rfl, rfl⟩
  rw [hg]
  exact lineCurveNatPoints_valid_genus_zero Γ (hf.comp Subtype.val_injective)

theorem in_eps : ∃ ε : ℕ+ → Qb p, IsCompatiblePrimitiveRootSystem₃ ε := ThricePuncturedLine.exists_compatible_rootsOfUnity ℚ_[p]

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
