import Mathlib
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.PatchingSystem
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Depth.KrullAssociatedPrimeBound
section
namespace FermatProofs.S_Module_depth_quotient_eq_depth

open IsLocalRing RingTheory

namespace DepthRegularRingsAndInertia

variable (R S M : Type*) [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
variable [AddCommGroup M] [Module R M] [Module S M] [Algebra R S] [IsScalarTower R S M]
variable [IsLocalHom (algebraMap R S)]

open IsLocalRing RingTheory Module RingTheory.Sequence

noncomputable section

scoped instance instSubsingletonQuotientOfSubsingleton [Subsingleton M] (N : Submodule R M) : Subsingleton (M ⧸ N) :=
  Function.Surjective.subsingleton N.mkQ_surjective

end

p2m_open "IsLocalRing Module.IsLocalRing PowerSeries FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.RingTheory"
open scoped Pointwise

noncomputable section

namespace PowerSeries
open PowerSeries

variable {R : Type*} [CommRing R]

section IsLocalRing

variable [IsLocalRing R]

scoped instance instIsLocalRingPowerSeries' : IsLocalRing R⟦X⟧ := inferInstanceAs (IsLocalRing (MvPowerSeries Unit R))

end IsLocalRing

attribute [local simp] FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia.PowerSeries.quotSMulTopPowerSeriesXAddEquiv_mk

end PowerSeries
p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

namespace IsLocalRing
p2m_open "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing"

variable (R : Type*) [CommRing R] [IsLocalRing R]

def IsCohenMacaulayOfDim (d : ℕ) : Prop :=
  ringKrullDim R = d ∧ Module.depth R R = d

namespace IsCohenMacaulayOfDim
open IsCohenMacaulayOfDim

variable {R} {d : ℕ}

private lemma _root_.Module.depth_le_depth_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    Module.depth R R ≤ Module.depth S S := by
  refine sSup_le_sSup ?_
  rintro _ ⟨s, hs, hs', rfl⟩
  refine ⟨s.map e, ?_, ?_, by simp⟩
  · exact (AddEquiv.isWeaklyRegular_congr (e := e.toAddEquiv)
      (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr
        fun r _ x ↦ by simp [smul_eq_mul]))).mp hs
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal a).mp (hs' a ha))
      (by simpa using hu.map e.symm.toRingHom)

p2m_alias "FermatProofs.S_Module_depth_quotient_eq_depth.Module.depth_le_depth_of_ringEquiv" "Module.depth_le_depth_of_ringEquiv"

lemma of_ringEquiv {S : Type*} [CommRing S] [IsLocalRing S] (e : R ≃+* S)
    (h : IsCohenMacaulayOfDim R d) : IsCohenMacaulayOfDim S d := by
  refine ⟨(ringKrullDim_eq_of_ringEquiv e).symm.trans h.1, le_antisymm ?_ ?_⟩
  · exact (Module.depth_le_depth_of_ringEquiv e.symm).trans (le_of_eq h.2)
  · exact (le_of_eq h.2.symm).trans (Module.depth_le_depth_of_ringEquiv e)

end IsCohenMacaulayOfDim
p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

end IsLocalRing
p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_open "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.RingTheory"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (IsLocalRing.exists_isSMulRegular_and_isSMulRegular_of_isDiscreteValuationRing)
p2m_open "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.RingTheory Submodule Pointwise"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_open "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.RingTheory"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_open "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.RingTheory Pointwise"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

end DepthRegularRingsAndInertia
p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia"

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes (DepthRegularRingsAndInertia.Module.depth_quotient_eq_depth)
theorem _root_.Module.depth_quotient_eq_depth
    {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R) [IsLocalRing (R ⧸ I)]
    (N : Type*) [AddCommGroup N] [Module R N] [Module (R ⧸ I) N] [IsScalarTower R (R ⧸ I) N] :
    Module.depth (R ⧸ I) N = Module.depth R N :=
  DepthRegularRingsAndInertia.Module.depth_quotient_eq_depth I N
end S_Module_depth_quotient_eq_depth
end FermatProofs
end
