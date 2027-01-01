import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FixedField
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EqualGenusRamification
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.LevelGenus
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.LevelActionKernel
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.CurveTower
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.QuotientTower
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.TwistedConstants
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.ExtensionAndLimit
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.EquivariantFixedFields
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.QuotientActionSubgroup
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.OpenKernel
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FamilyTower
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantBaseChange
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.AffinePoints
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Sections.AllSections
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Graphs.LargeOrbits
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.ChowForm.OneComponent
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Counting.PlacesOverPoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.ChowForm.Pullback
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.ChowForm.Existence
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Counting.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.Connectedness
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Graphs.Coverings
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Graphs.CutEdge
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Graphs.DeepCovers
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Graphs.Flows
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.EdgeForms
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.ResidueFunctionField
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Extensions
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.NormSplitting
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.PrimitivePolynomials
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Separation
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Genericity.Determinant
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Genericity.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Genericity.SpecialFibre
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Sections.Lagrangian
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.GaussValuation.Lattice
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.ChowForm.LinearForms
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FixedFields.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.LogarithmicResidues
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.ChowForm.GeneralPosition
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Sections.BasePointFree
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Sections.NoLine
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.Norm
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.FunctionFields.OverconvergentSections
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Sections.Pencils
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Sections.Finiteness
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Quotients.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.Action
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.Gluing
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.EulerCharacteristic
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.Differentials
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Regions.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Regions.Linear
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Regions.Residues
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Regions.Nodes
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Regions.Additivity
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Sections.Scaling
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.Shrinking
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Graphs.Shape
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Graphs.GenusSum
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Ultraproducts.FiniteElements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Ultraproducts.OneComponent
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Ultraproducts.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.ChowForm.Uniqueness
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.ChowFormExistence
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Comparison.Part00
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Comparison.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Comparison.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Comparison.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Comparison.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Comparison.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.VertexUnitConstant
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Comparison.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.LinearConstancy
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.LocalSwap
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.CurveConstruction
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.PointsByRegularFunctions
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.RiemannHurwitz
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.LineEdges
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.FixedFieldDegree
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.OpenKernelField
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.TangentCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.IntegralFunctionValue
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.KodairaSpencer.CommonZeros
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.CurveCriterionTop
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FiniteIndex
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.FixedRing.BoundedUnramified
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Uniqueness
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.GaussNorm
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.ChartSolutions.Existence
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Sheets.ApproximateIdempotent
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Sheets.Solution
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Charts.EndKummerBound
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.KummerRoots
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.KodairaSpencer.TateVanishing
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.KodairaSpencer.Places
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Sheets.RankOnePlaces
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.OneCurveFibre
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.FiniteExtension
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.PlaceConjugacy
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.SimplePoleForms
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part14
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Assembly.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Assembly.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.MaximalFamily
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.Rigidity
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.FrattiniLevels
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.SmoothFibreTower
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.EquivariantDescent
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part40


namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Smooth
open ProPGrothendieck.TowerLevels₃

theorem curve_descends {p : ℕ} [Fact p.Prime] {k Q E : Type} [Field k] [Algebra k (PadicAlgCl p)]
    [Algebra.IsAlgebraic k (PadicAlgCl p)] [Group Q] [TopologicalSpace Q] [ProPGrothendieck.MeasureValuedCocycles.Pf Q] [Group E]
    [TopologicalSpace E] [ProPGrothendieck.MeasureValuedCocycles.Pf E] {j : Q →* E} {π : E →* Gal(PadicAlgCl p/k)} {κ : E →* MulAut Q}
    {r : E →* AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicAbsGaloisGroup p} (hp : p ≠ 2) (hk : ProPGrothendieck.IsSubPadic p k) (exact : ProPGrothendieck.TowerLevels₃.IsGaloisExtensionBy j π κ)
    (hπ : Function.Surjective π) (hr : Continuous r) (hπr : ∀ e, ⇑(r e) = π e)
    (h : ProPGrothendieck.MarkedSurfaceGroups.ActsAsOnCurve p κ r Set.univ {p} {{1}}) : ProPGrothendieck.SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} {{1}} j π := by
  have ⟨hj, hinj, _, _, _, hκ⟩ := exact
  have hc : Continuous fun z : E × Q => κ z.1 z.2 := (hj.isClosedEmbedding hinj).isInducing.continuous_iff.2 <|
    ((continuous_fst.mul hj.snd').mul continuous_fst.inv).congr fun z => (hκ z.1 z.2).symm
  obtain ⟨T, type, inertia, near⟩ := ProPGrothendieck.MotivicMarkedExtensions.W.tt_tw (κ := κ) hp hr (fun x => hc.comp (.prodMk_left x)) ⊤ h
  have kept : ProPGrothendieck.TowerLevels₃.IsStableUnderAction κ (⋃₀ ProPGrothendieck.TowerLevels₃.PlaceStabilizers (PadicAlgCl p) T.af) := by
    rw [inertia, Set.sUnion_singleton]
    rintro e _ rfl
    exact map_one (κ e)
  obtain ⟨T', Φ, type', inertia', semilinear, hΦ⟩ :=
    levelsBind_of_towerHasLevels (curveTower_CM fx_holds₂ gs_holds₂) (gu_of_rk curveTower_RK) (lv_of_f0 curveTower_F0) (xt_of_hm hm_holds) curveTower_LM p _ Q hp ⟨.id _⟩ k E j π κ hk exact
      {p} _ T ⟨.id _⟩ type kept fun l hl => by
    obtain ⟨L, i, hi, full⟩ := (lv_of_f0 curveTower_F0 p _ Q hp ⟨.id _⟩ {p} T type).2 l
    refine ⟨L, full, fun B => ?_⟩
    obtain ⟨W, hW, ho, h1⟩ := mem_nhds_iff.1 (near (B.map ⟨i, i.injective⟩))
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
    refine ⟨U.toOpenSubgroup, fun e he => ?_⟩
    obtain ⟨τ, hτ⟩ := hW (hU he)
    rw [← hπr]
    exact ProPGrothendieck.MotivicMarkedExtensions.W.tt_dn l hi (fun e => hc.comp (.prodMk_right e)) kept hl B hτ
  rw [← inertia, ← inertia']
  exact curveTower_FN curveTower_F0 p _ Q hp ⟨.id _⟩ k E j π κ hk exact hπ {p} T' Φ type' semilinear hΦ

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Smooth
