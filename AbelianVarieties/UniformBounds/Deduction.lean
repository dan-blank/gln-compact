import AbelianVarieties.UniformBounds.VarietiesToLattices
import AbelianVarieties.UniformBounds.LatticeTheorem

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds
open AbelianTheorem Module Matrix CategoryTheory MonObj
open SiegelZilberPink.MumfordTateComplexityBound (Fld)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure Rest : Prop where
  lat : LatticeUniformBounds
  num : NumericalBounds₂
  cnt : SmallSubspaceCount
  bas : PeriodBasisChange₂
  fld : CompositumDegreeBound
  frm : TorsionFrameExistence
  pol : InvariantPolarizationExistence
  nor : NormalityOfFrameSystems
  auxiliary_property_holds : HomOverGroundFieldDual
  up : GeometricPointsBaseChange
  homOverClosureDual_holds₂ : HomOverClosureDual
  marking₂ : MarkingOfAbelianVariety
  res : GaloisRestrictionExistence
  per : PeriodLatticeExistence
  tend : TorsionEndomorphismTransfer
  tnear : TorsionPointsInKernel
  tateTorsionTransfer₂ : TateTorsionTransfer
  tsub : TorsionSubgroupTransfer
  torsionCMTransfer₂ : TorsionCMTransfer
  torsionFixedPointOfPrimeGroup₂ : TorsionFixedPointOfPrimeGroup

end AbelianUniformBounds
