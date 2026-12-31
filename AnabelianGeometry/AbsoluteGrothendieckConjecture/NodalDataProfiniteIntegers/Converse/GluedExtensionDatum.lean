import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.KummerCocycleTransport
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.VertexCurve
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.GluedExtensionCurves

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA MkAll cu)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups MarkedSurfaceExtensionHypotheses Nod Can WeightAndNoNodeAtSmallLevels)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd MarkedFunctionFieldAction IdentifiesCurve Cmp Over grd IsEdgeExtension)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
open AbsoluteGrothendieck.MarkedGraphOfGroups (as_prj as_inc_val as_cyc_iff)
variable {p : ℕ} [Fact p.Prime]

theorem isAffineHyperbolicExtension_of_hyp {Γ : Subgroup (padicAbsGaloisGroup p)} {B J : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    {pr : B →* Γ} {y : J → pr.ker} {g m : ℕ} {α β : Fin g → pr.ker} {ev : Fin m ≃ J}
    (h : IsAffineMarkedExtension p pr α β fun j : Fin m => y (ev j)) : IsAffineHyperbolicExtension pr.ker.subtype (Γ.subtype.comp pr) y g := by
  refine ⟨continuous_subtype_val, Subtype.val_injective, continuous_subtype_val.comp h.2.1, ?_, ?_,
    m, α, β, _, ev, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun j => ⟨1, by rw [one_mul, inv_one, mul_one]⟩⟩
  · convert h.1 using 2
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 h.2.2.1, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  · rw [Subgroup.range_subtype, ← MonoidHom.comap_ker, Subgroup.ker_subtype]
    rfl

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
