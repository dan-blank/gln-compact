import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.KernelStatement
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.Construction
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.TowerAssembly
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveTowers.FamilyAssembly

namespace ProPGrothendieck.NodalFibres
open ProPGrothendieck.SurfaceActionLimitTower.J ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.TowerLevels₃
theorem nodalFibres_fy_holds : EdgesReadOnForms := by
  obtain ⟨ine, d0, d1, d2, d6, -, -, flo, sum, cov, cpl, quo, deep, gen⟩ := chowFormLimitsAgree_and_flowExistence_and_quotientTower
  have fa := fixedPointElementsNodalImage_of NodalCurveReduction.functionAndNormValues gen
  exact edgesReadOnForms_of_padicInertiaDescription fa (nodalCurveFixedElements_of_genusGrowth cov quo (sharpCount_of_flowExistence flo) genusGrowthRamifiedEdges_holds flowOverEdgeExists_holds (genusOneLevels_of_genusGrowthRamifiedEdges cov (NodalCurveReduction.sharpCount_of_flowExistence_cov flo cov) cpl quo (sharpCount_of_flowExistence flo) sum genusGrowthRamifiedEdges_holds) fa) deep ine d0 d1 d2 d6
end ProPGrothendieck.NodalFibres
