import AbelianVarieties.UniformBounds.Basic
import AbelianVarieties.EffectiveTheta.Variety.Defs
import AbelianVarieties.UniformBounds.LatticeMarkingStatements
import AbelianVarieties.EffectiveTheta.Theta.Parts
import AbelianVarieties.ThetaFunctions.Exponential.AbelianVariety
import AbelianVarieties.EffectiveTheta.Equations.Main
import AbelianVarieties.ThetaFunctions.Uniformization.EquivariantDescent
import AbelianVarieties.ThetaFunctions.Exponential.Morphisms
import AbelianVarieties.UniformBounds.LatticeTheorem
import AbelianVarieties.EffectiveTheta.Torsion.Rational
import AbelianVarieties.EffectiveTheta.Theta.Derivatives
import AbelianVarieties.UniformBounds.Endomorphisms.Adjoint
import AbelianVarieties.UniformBounds.Endomorphisms.Averaging
import AbelianVarieties.UniformBounds.MumfordTate.SmallAdmissibleAlgebra
import AbelianVarieties.UniformBounds.Endomorphisms.Discriminant
import AbelianVarieties.UniformBounds.GaloisAction.ComplexConjugation
import AbelianVarieties.UniformBounds.LatticeBounds.IntegerMatrixBox
import AbelianVarieties.UniformBounds.MumfordTate.HodgeBound
import AbelianVarieties.UniformBounds.LatticeBounds.HermiteReduction
import AbelianVarieties.UniformBounds.LatticeBounds.Part01
import AbelianVarieties.UniformBounds.Isogenies.Image
import AbelianVarieties.UniformBounds.Isogenies.Basic
import AbelianVarieties.UniformBounds.Isogenies.Conjugation
import AbelianVarieties.UniformBounds.Isogenies.SmallIsogeny
import AbelianVarieties.UniformBounds.LatticeBounds.Part02Key
import AbelianVarieties.UniformBounds.LatticeBounds.ReducedBasisGenerators
import AbelianVarieties.UniformBounds.Markings.SignChange
import AbelianVarieties.UniformBounds.Markings.IsogeniesAndPowers
import ZilberPink.Shimura.SiegelSpace.UnimodularLatticeEmbedding
import AbelianVarieties.UniformBounds.Markings.Sum
import AbelianVarieties.UniformBounds.MumfordTate.Algebra
import AbelianVarieties.UniformBounds.LatticeBounds.NumericalBounds
import AbelianVarieties.UniformBounds.Endomorphisms.Order
import AbelianVarieties.UniformBounds.LatticeBounds.Projection
import AbelianVarieties.UniformBounds.Isogenies.SummandLattice
import AbelianVarieties.UniformBounds.LatticeBounds.Reduction
import AbelianVarieties.UniformBounds.MumfordTate.TraceRelations
import AbelianVarieties.UniformBounds.LatticeBounds.Smallness
import AbelianVarieties.UniformBounds.Isogenies.Subgroups
import AbelianVarieties.UniformBounds.Isogenies.SubgroupLattice
import AbelianVarieties.UniformBounds.Torsion.Tate
import AbelianVarieties.UniformBounds.Torsion.Diagonal
import AbelianVarieties.UniformBounds.Markings.Zarhin
import AbelianVarieties.UniformBounds.Periods.CoherentResidues

set_option autoImplicit false
namespace AbelianUniformBounds

theorem xZH : CoherentResidueProperties := P.zh
theorem xIS1 : IS1 := P.is1 xZH
theorem conjugationAlongIsogenies_holds : ConjugationAlongIsogenies := P.is2 xZH xIS1
theorem adjoint_holds : AdjointClosureOfEndomorphisms := P.adj xZH
theorem averaging_holds : AVG := P.avg xZH xIS1 adjoint_holds
theorem sublatticeBasis_holds : SublatticeBasis := P.sublatticeBasis_of_residueProperties xZH
theorem keyBound_holds : KeyAveragingOfFull := P.key sublatticeBasis_holds
theorem latticeTate_holds : LatticeTate := P.tate xZH xIS1 adjoint_holds
theorem primeProjectorOfAveraging_holds : PrimeProjectorOfAveraging := P.primeProjector_of_adjoint xIS1 adjoint_holds
theorem latticeTorsionBound_holds : LatticeTorsionBound := P.tor
theorem subgroupBound_holds : StableSubgroupOfIsogenyBound := P.sub sublatticeBasis_holds
theorem imageBound_holds : GaloisImageOfStableSubgroups := P.img
theorem hermiteReduction_holds : HermiteReduction := P.her
theorem smallIntegralGenerators_holds : SmallIntegralGenerators := P.small_generators_reduced_basis
theorem reduction_holds : PolarizedLatticeReduction := P.red hermiteReduction_holds
theorem smallHom_holds : SmallHomomorphismSpan := P.sml xIS1 adjoint_holds smallIntegralGenerators_holds
theorem genericElement_holds : InjectiveElementOfSpan := P.gen
theorem numericalBounds_holds : NumericalBounds₂ := P.num
theorem isogenyBound_holds : LatticeIsogenyBound := P.iso xIS1 reduction_holds smallHom_holds genericElement_holds numericalBounds_holds
theorem discriminantBound_holds : DiscriminantBound₃ := P.disc
theorem order_property_holds : EndomorphismOrderBound := P.ord xIS1 adjoint_holds reduction_holds smallIntegralGenerators_holds discriminantBound_holds numericalBounds_holds
theorem complexityDegreeBound_holds : ComplexityDegreeBound₂ := P.auxiliaryClaim numericalBounds_holds
theorem rational_trace_relations_holds : RationalTraceRelations := P.rel
theorem mumfordTateAlgebra_holds : MumfordTateSmallSpan := P.mumfordTateSpan rational_trace_relations_holds numericalBounds_holds
theorem projection_holds : HomProjectionBound := P.prj adjoint_holds numericalBounds_holds
theorem hodgeIsogenyTransport_holds : HodgeIsogenyTransport := P.hpr
theorem smallHodgeAlgebra_holds : SmallHodgeAlgebra := P.hdg reduction_holds projection_holds smallHom_holds genericElement_holds hodgeIsogenyTransport_holds numericalBounds_holds
theorem markingSum_holds : MarkingSum := P.markingSum_holds₂
theorem markingConjugate_holds : MarkingConjugate := P.markingConjugate_holds₂
theorem markingIsogeny_holds : MarkingIsogeny := P.markingIsogeny_of_coherentResidues xZH
theorem zarhinTrick_holds : ZarhinTrick := P.zarhinTrick_holds₂ xZH (SiegelZilberPinkAssembly.galoisMarkingExists_of_open ⟨⟩)
theorem leaves : Leaves := ⟨xIS1, conjugationAlongIsogenies_holds, averaging_holds, keyBound_holds, latticeTate_holds, primeProjectorOfAveraging_holds, latticeTorsionBound_holds, subgroupBound_holds, imageBound_holds, isogenyBound_holds,
  order_property_holds, numericalBounds_holds, complexityDegreeBound_holds, mumfordTateAlgebra_holds, projection_holds, smallHodgeAlgebra_holds, markingSum_holds, markingConjugate_holds, markingIsogeny_holds, zarhinTrick_holds⟩
end AbelianUniformBounds
