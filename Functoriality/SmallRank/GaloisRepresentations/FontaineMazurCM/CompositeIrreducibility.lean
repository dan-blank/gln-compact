import Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.DualImage
import Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingSteps
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open TotallyRealModularity (hp2 pl)
noncomputable section
namespace ModularityOverCMFields.U
namespace GenericPrimeChange

theorem closure_ex (M : Fld) [FiniteDimensional ℚ M] : ∃ X : Fld, FiniteDimensional ℚ X ∧ GalOver ⊥ X ∧ M ≤ X := by
  let C : Fld := IntermediateField.normalClosure ℚ M Qb
  have le : M ≤ C := fun z hz => AlgHom.fieldRange_le_normalClosure M.val ⟨⟨z, hz⟩, rfl⟩
  have nq : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
  have nn : Normal ℚ (IntermediateField.normalClosure ℚ M Qb) := normalClosure.normal ℚ M Qb
  have fN : FiniteDimensional ℚ (IntermediateField.normalClosure ℚ M Qb) := inferInstance
  refine ⟨C, fN, ⟨bot_le, fun g _ h hh => ?_⟩, le⟩
  have key : ∀ (s : G) (z : Qb), z ∈ C → s z ∈ C := fun s z hz =>
    IntermediateField.normal_iff_forall_map_le.1 nn (s : Qb →ₐ[ℚ] Qb) ⟨z, hz, rfl⟩
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => ?_
  have h2 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ (key g⁻¹ z hz)
  simp only [AlgEquiv.mul_apply]
  rw [h2]
  simp

end GenericPrimeChange
end ModularityOverCMFields.U
