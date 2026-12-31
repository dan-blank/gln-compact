import AbelianVarieties.UniformBounds.Part02
import ZilberPink.SiegelEffective.Assembly.UniformBound
import ZilberPink.Siegel.ThetaHeightExplicit.JacobiReduction
import AbelianVarieties.UniformBounds.Endomorphisms.Adjoint
import AbelianVarieties.UniformBounds.MumfordTate.SmallAdmissibleAlgebra
import AbelianVarieties.UniformBounds.LatticeBounds.IntegerMatrixBox
import AbelianVarieties.UniformBounds.Isogenies.Basic
import AbelianVarieties.UniformBounds.LatticeBounds.ReducedBasisGenerators
import AbelianVarieties.UniformBounds.MumfordTate.Algebra
import AbelianVarieties.UniformBounds.LatticeBounds.NumericalBounds
import AbelianVarieties.UniformBounds.LatticeBounds.Projection
import AbelianVarieties.UniformBounds.MumfordTate.TraceRelations
import AbelianVarieties.UniformBounds.LatticeBounds.Smallness
import AbelianVarieties.UniformBounds.Periods.CoherentResidues
import AbelianVarieties.UniformBounds.AndrePinkZannier.OrbitDensity
import AbelianVarieties.UniformBounds.AndrePinkZannier.CountLevelChange
import AbelianVarieties.UniformBounds.AndrePinkZannier.Part04
import AbelianVarieties.UniformBounds.AndrePinkZannier.RationalElementDensity
import AbelianVarieties.UniformBounds.AndrePinkZannier.Degrees
import AbelianVarieties.UniformBounds.AndrePinkZannier.Dimension
import AbelianVarieties.UniformBounds.AndrePinkZannier.SliceEmbedding
import AbelianVarieties.UniformBounds.AndrePinkZannier.Defect
import AbelianVarieties.UniformBounds.AndrePinkZannier.LevelBound
import AbelianVarieties.UniformBounds.AndrePinkZannier.Fibres
import AbelianVarieties.UniformBounds.AndrePinkZannier.DensityFromUniform
import AbelianVarieties.UniformBounds.AndrePinkZannier.OptimalDefectZero
import AbelianVarieties.UniformBounds.AndrePinkZannier.OptimalOrbitPoints
import AbelianVarieties.UniformBounds.AndrePinkZannier.NonOptimalPoint
import AbelianVarieties.UniformBounds.AndrePinkZannier.GeneralPoint
import AbelianVarieties.UniformBounds.MumfordTate.HodgeBound
import AbelianVarieties.UniformBounds.AndrePinkZannier.IsolatedPoints
import AbelianVarieties.UniformBounds.AndrePinkZannier.LeastSpecialSubvariety
import AbelianVarieties.UniformBounds.AndrePinkZannier.MovingFibres
import AbelianVarieties.UniformBounds.AndrePinkZannier.NumericalBounds.Part01
import AbelianVarieties.UniformBounds.AndrePinkZannier.OptimalInProduct
import AbelianVarieties.UniformBounds.AndrePinkZannier.IsogeniesHeckeOrbits
import AbelianVarieties.UniformBounds.AndrePinkZannier.SliceClosedSets
import AbelianVarieties.UniformBounds.AndrePinkZannier.QuotientOverPoint
import AbelianVarieties.UniformBounds.AndrePinkZannier.RealSpans
import AbelianVarieties.UniformBounds.AndrePinkZannier.BlockSumLieAlgebras
import AbelianVarieties.UniformBounds.AndrePinkZannier.CongruenceGroup
import AbelianVarieties.UniformBounds.AndrePinkZannier.SpecialPointFibres
import AbelianVarieties.UniformBounds.AndrePinkZannier.BoundedOptimalSubvarieties
import AbelianVarieties.UniformBounds.AndrePinkZannier.Lemmas
import AbelianVarieties.UniformBounds.AndrePinkZannier.WeaklySpecialFibres

set_option autoImplicit false
namespace AndrePinkZannierTheory
section
open SiegelZilberPink SiegelEffective SiegelZilberPinkAssembly SiegelEffective.EffectiveBoundCorollaries
private theorem uB : U.FibrePowerBlockStatement := U.FibrePowerBlockStatement.blk (rational_symplectic_action_properties_of_open ⟨⟩)
private theorem uG : U.GenericTupleIndependence := U.GenericTupleIndependence.gen_of fx uB
private theorem levelStatement_holds : U.LevelChangeOfLocus := U.LevelChangeOfLocus.of fx (size_lemma_7 ⟨⟩) (siegelSpace_lemma_12 ⟨⟩) (siegelSpace_lemma_15 ⟨⟩) (norm_of_open ⟨⟩) U.LevelRatioIntegrality.holds
private theorem cutStatement_holds : U.FibrePowerCutStatement := U.FibrePowerCutStatement.cut_of (commutativeAlgebra_lemma_1 ⟨⟩) (commutativeAlgebra_lemma_2 ⟨⟩) (commutativeAlgebra_lemma_4 ⟨⟩) (mod_of_open ⟨⟩)
private theorem uKEY : U.KEY := U.KEY.key_of fx (weaklySpecialAlgebraicity_of_open ⟨⟩) uB (U.FibrePowerLieAlgebraProjection.up_of (lieAlgebra_lemma_4 ⟨⟩) (lieAlgebra_lemma_7 ⟨⟩) (lieAlgebra_lemma_9 ⟨⟩) (specialDomainsAdmissible_of_open ⟨⟩) uB)
  (U.SingleFactorSupport.low_of fx (lieAlgebra_lemma_4 ⟨⟩) (weaklySpecialAlgebraicity_of_open ⟨⟩) uB) uG cutStatement_holds
private theorem relative_first_ingredient : U.GenericTupleParameters := U.GenericTupleParameters.par_of fx uB uG U.FibrePowerGrowthStatement.gr U.LevelRatioIntegrality.holds
private theorem descentStatement_holds : U.FibrePowerRelationDescent := U.FibrePowerRelationDescent.of fx (size_lemma_7 ⟨⟩) (siegelSpace_lemma_12 ⟨⟩) (siegelSpace_lemma_15 ⟨⟩) (norm_of_open ⟨⟩) U.FibrePowerGrowthStatement.gr U.LevelRatioIntegrality.holds levelStatement_holds
private theorem relative_second_ingredient : U.ConeIdealTreeStatement := U.ConeIdealTreeStatement.coneIdealTreeStatement_holds J.mem_iff_quarterCondition fx
private theorem frameAndPassageToGroup_holds : U.FrameAndPassageToGroup := U.theta_level_count_of fx J.mem_iff_quarterCondition good_holds effectiveProjectorSizeBound_holds pkg thetaConstantsClass_holds rest.cnt (MumfordTateComplexityBound.effectiveEstimate_of J.frame3 lemNn)
  (rest.eqn (thetaRelationsFinitelyGenerated_of_open ⟨⟩) rest.cut) J.htn (MumfordTateComplexityBound.effective_complexity_bound_of_frame J.frame3)
end
theorem xRS : RealSpanCharacterisation := P.rs
theorem orbitStatement_holds : IsogenyOrbitPairs := P.orb xRS (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩)
theorem moving_fibres_holds : FibreSymplecticTranslation := P.fibreSymplecticTranslation_holds (SiegelZilberPinkAssembly.rational_symplectic_action_properties_of_open ⟨⟩)
theorem lie_algebra_block_sum_holds : BlockSumLieSlices := P.slc xRS (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩)
theorem fibreStatement_holds : FibreLieAlgebra := P.fib xRS (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_4 ⟨⟩)
theorem secondProjectionDimension_holds : SecondProjectionDimension := P.dmn (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_4 ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_5 ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_7 ⟨⟩) (SiegelZilberPinkAssembly.specialDomainsAdmissible_of_open ⟨⟩)
theorem leastSpecialSubvariety_holds : LeastSpecialSubvariety := P.leastSpecialSubvariety_of_weaklySpecialAlgebraicity moving_fibres_holds lie_algebra_block_sum_holds fibreStatement_holds secondProjectionDimension_holds (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.rational_symplectic_action_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_4 ⟨⟩) (SiegelZilberPinkAssembly.weaklySpecialAlgebraicity_of_open ⟨⟩)
theorem fullSymplecticSummand_holds : FullSymplecticSummand := P.fullSymplecticSummand_holds₂ (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_4 ⟨⟩)
theorem embeddingStatement_holds : BlockSumEmbedding := P.emb fullSymplecticSummand_holds (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.rational_symplectic_action_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.theta_properties_at_good_level ⟨⟩) (SiegelZilberPinkAssembly.weaklySpecialAlgebraicity_of_open ⟨⟩)
theorem genericPointSpecialClosure_holds : GenericPointSpecialClosure := P.genericPointSpecialClosure_holds₂ xRS leastSpecialSubvariety_holds embeddingStatement_holds SiegelEffective.fx
theorem passageToQuotient_holds : QuotientPassage := P.quotientPassage_holds moving_fibres_holds leastSpecialSubvariety_holds genericPointSpecialClosure_holds SiegelEffective.fx (SiegelZilberPinkAssembly.finiteOrbitQuotient_of_open ⟨⟩) (SiegelZilberPinkAssembly.weaklySpecialAlgebraicity_of_open ⟨⟩)
theorem fewOptimalAtLevel_holds : FewOptimalAtLevel := P.few uKEY levelStatement_holds relative_first_ingredient descentStatement_holds relative_second_ingredient frameAndPassageToGroup_holds
theorem density_holds : WeaklySpecialDensity := P.den
theorem fibreOrbitDensity_holds : FibreOrbitDensity := P.clo xRS fibreStatement_holds density_holds (SiegelZilberPinkAssembly.rational_symplectic_action_properties_of_open ⟨⟩)
theorem weaklySpecialFibre_holds : WeaklySpecialFibre := P.weaklySpecialFibre_holds₂ xRS fibreStatement_holds (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_4 ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_5 ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_9 ⟨⟩)
theorem fibreOverSpecialPoint_holds : FibreOverSpecialPoint := P.fibreOverSpecialPoint_holds₂ xRS fibreStatement_holds (SiegelZilberPinkAssembly.complex_structure_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_4 ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_9 ⟨⟩) (SiegelZilberPinkAssembly.specialDomainsAdmissible_of_open ⟨⟩)
theorem congruenceSubgroupFrame_holds : CongruenceSubgroupFrame := P.snd passageToQuotient_holds fewOptimalAtLevel_holds orbitStatement_holds moving_fibres_holds fibreStatement_holds fibreOrbitDensity_holds weaklySpecialFibre_holds fibreOverSpecialPoint_holds (SiegelZilberPinkAssembly.rational_symplectic_action_properties_of_open ⟨⟩) (SiegelZilberPinkAssembly.lieAlgebra_lemma_9 ⟨⟩) (SiegelZilberPinkAssembly.specialDomainsAdmissible_of_open ⟨⟩)
theorem degreeScaling_holds : DegreeScaling := P.degreeScaling_holds₂ (SiegelZilberPinkAssembly.theta_properties_at_good_level ⟨⟩)
theorem order_property_holds : SliceOrderCorrespondence := P.ord embeddingStatement_holds
theorem existsOptimalSubvariety_holds : ExistsOptimalSubvariety := P.exo (SiegelZilberPinkAssembly.abstractSpace_lemma_7 ⟨⟩)
theorem optimality_holds : OptimalityTransfer := P.opt leastSpecialSubvariety_holds order_property_holds genericPointSpecialClosure_holds existsOptimalSubvariety_holds SiegelEffective.fx
theorem fewOptimalOfBoundedDegree_holds : FewOptimalOfBoundedDegree := P.fewOptimalOfBoundedDegree_holds₂ fewOptimalAtLevel_holds cutStatement_holds embeddingStatement_holds degreeScaling_holds order_property_holds optimality_holds SiegelEffective.fx
theorem cutChangeOfLevel_holds : LevelChangeOfCuts := P.levelChangeOfCuts_holds passageToQuotient_holds SiegelEffective.U.LevelRatioIntegrality.holds SiegelEffective.fx
theorem ackermannInequalities_holds : AckermannInequalities := P.ackermannInequalities_holds₂
theorem optimal_defect_zero_holds : OptimalDefectZeroBound := P.fr1 existsOptimalSubvariety_holds (SiegelZilberPinkAssembly.abstractSpace_lemma_7 ⟨⟩)
theorem isolatedPointOptimal_holds : IsolatedPointOptimal := P.isl existsOptimalSubvariety_holds
theorem isolatedPointsBound_holds : IsolatedPointsBound := P.fr2 isolatedPointOptimal_holds (SiegelZilberPinkAssembly.abstractSpace_lemma_7 ⟨⟩)
theorem pinkAtFrames_holds : PinkAtFrames := P.fr3 existsOptimalSubvariety_holds (SiegelZilberPinkAssembly.abstractSpace_lemma_7 ⟨⟩)
theorem andrePinkZannierOfUniform_holds : AndrePinkZannierOfUniform := P.fin fewOptimalAtLevel_holds congruenceSubgroupFrame_holds SiegelEffective.fx
theorem words : Words := words_of orbitStatement_holds congruenceSubgroupFrame_holds
theorem uniform : Uniform := uniform_of fewOptimalAtLevel_holds fewOptimalOfBoundedDegree_holds congruenceSubgroupFrame_holds cutChangeOfLevel_holds ackermannInequalities_holds optimal_defect_zero_holds isolatedPointsBound_holds pinkAtFrames_holds
theorem andrePinkZannier : AndrePinkZannier := andrePinkZannierOfUniform_holds uniform
end AndrePinkZannierTheory
