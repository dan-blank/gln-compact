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

@[stacks 00LK]
lemma Module.depth_le_krullDim_support [Nontrivial M] [Module.Finite R M] :
    .some (Module.depth R M) ≤ Order.krullDim (Module.support R M) :=
  _root_.FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia.Module.depth_le_krullDim_support R M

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

lemma ringKrullDim_eq (h : IsCohenMacaulayOfDim R d) : ringKrullDim R = d := h.1

lemma depth_eq (h : IsCohenMacaulayOfDim R d) : Module.depth R R = d := h.2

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

lemma of_field (K : Type*) [Field K] : IsCohenMacaulayOfDim K 0 :=
  _root_.FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia.IsLocalRing.IsCohenMacaulayOfDim.of_field K

lemma of_isDiscreteValuationRing (𝓞 : Type*) [CommRing 𝓞] [IsDomain 𝓞]
    [IsDiscreteValuationRing 𝓞] : IsCohenMacaulayOfDim 𝓞 1 :=
  _root_.FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia.IsLocalRing.IsCohenMacaulayOfDim.of_isDiscreteValuationRing 𝓞

end IsCohenMacaulayOfDim
p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

end IsLocalRing
p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

namespace PowerSeries
open PowerSeries

p2m_open "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing"

variable (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

theorem isCohenMacaulayOfDim_succ {d : ℕ} (h : IsCohenMacaulayOfDim R d) :
    IsCohenMacaulayOfDim R⟦X⟧ (d + 1) :=
  _root_.FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia.PowerSeries.isCohenMacaulayOfDim_succ R h

end PowerSeries
p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_open "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.RingTheory"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

theorem IsLocalRing.IsCohenMacaulayOfDim.exists_isSMulRegular_and_isSMulRegular
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {d : ℕ}
    (hCM : IsCohenMacaulayOfDim R d)
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hd : 0 < d) (hM : 0 < Module.depth R M) :
    ∃ x ∈ maximalIdeal R,
      x ∉ (maximalIdeal R) ^ 2 ∧ IsSMulRegular R x ∧ IsSMulRegular M x :=
  _root_.FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia.IsLocalRing.IsCohenMacaulayOfDim.exists_isSMulRegular_and_isSMulRegular hCM M hd hM

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (IsLocalRing.exists_isSMulRegular_and_isSMulRegular_of_isDiscreteValuationRing)
example (𝓞 : Type*) [CommRing 𝓞] [IsDomain 𝓞] [IsDiscreteValuationRing 𝓞] :
    ∃ x ∈ maximalIdeal 𝓞,
      x ∉ (maximalIdeal 𝓞) ^ 2 ∧ IsSMulRegular 𝓞 x ∧ IsSMulRegular 𝓞 x := by
  refine IsLocalRing.exists_isSMulRegular_and_isSMulRegular_of_isDiscreteValuationRing 𝓞 𝓞 ?_
  rw [(IsCohenMacaulayOfDim.of_isDiscreteValuationRing 𝓞).depth_eq]
  exact_mod_cast Nat.one_pos

p2m_open "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.RingTheory Submodule Pointwise"

noncomputable section

namespace Module
open Module

universe u

variable {R : Type*} [CommRing R] [IsLocalRing R]

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

end Module
p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

section DepthExamples

variable (K : Type) [Field K]

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (Module.depth_quotSMulTop_succ_eq PowerSeries.X_mem_maximalIdeal PowerSeries.isSMulRegular_X)
example : Module.depth (PowerSeries K) (QuotSMulTop (PowerSeries.X : PowerSeries K)
      (PowerSeries K)) + 1 = Module.depth (PowerSeries K) (PowerSeries K) :=
  Module.depth_quotSMulTop_succ_eq (PowerSeries K)
    PowerSeries.X_mem_maximalIdeal PowerSeries.isSMulRegular_X

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (Module.ringKrullDim_quotient_span_singleton_succ)
example : ringKrullDim ((PowerSeries K) ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)}) + 1 =
      ringKrullDim (PowerSeries K) :=
  Module.ringKrullDim_quotient_span_singleton_succ (PowerSeries K)
    PowerSeries.isSMulRegular_X PowerSeries.X_mem_maximalIdeal

attribute [local instance] FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia.instIsLocalRingQuotientPowerSeriesIdealSpanSingletonSetX

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (Module.depth_quotient_quotSMulTop_succ_eq)
example : Module.depth ((PowerSeries K) ⧸ Ideal.span {(PowerSeries.X : PowerSeries K)})
      (QuotSMulTop (PowerSeries.X : PowerSeries K) (PowerSeries K)) + 1 =
      Module.depth (PowerSeries K) (PowerSeries K) :=
  Module.depth_quotient_quotSMulTop_succ_eq (PowerSeries K)
    PowerSeries.X_mem_maximalIdeal PowerSeries.isSMulRegular_X

end DepthExamples
p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_open "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.RingTheory"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

namespace DepthZeroAssociatedPrime
open DepthZeroAssociatedPrime

example (𝓞 : Type*) [CommRing 𝓞] [IsDomain 𝓞] [IsDiscreteValuationRing 𝓞] :
    Module.depth 𝓞 𝓞 = 1 := by
  exact_mod_cast (IsLocalRing.IsCohenMacaulayOfDim.of_isDiscreteValuationRing 𝓞).depth_eq

example (K : Type*) [Field K] : Module.depth K K = 0 := by
  exact_mod_cast (IsLocalRing.IsCohenMacaulayOfDim.of_field K).depth_eq

end DepthZeroAssociatedPrime
p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_open "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.RingTheory Pointwise"

noncomputable section

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

section Unmixedness

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

namespace IsLocalRing
p2m_open "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing"

namespace IsCohenMacaulayOfDim
open IsCohenMacaulayOfDim

theorem ringKrullDim_quotient_eq_of_mem_associatedPrimes {d : ℕ}
    (hCM : IsCohenMacaulayOfDim R d) {p : Ideal R}
    (hp : p ∈ associatedPrimes R R) :
    ringKrullDim (R ⧸ p) = ringKrullDim R :=
  _root_.FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia.IsLocalRing.IsCohenMacaulayOfDim.ringKrullDim_quotient_eq_of_mem_associatedPrimes hCM hp

theorem mem_minimalPrimes_of_mem_associatedPrimes {d : ℕ}
    (hCM : IsCohenMacaulayOfDim R d) {p : Ideal R}
    (hp : p ∈ associatedPrimes R R) :
    p ∈ minimalPrimes R :=
  _root_.FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia.IsLocalRing.IsCohenMacaulayOfDim.mem_minimalPrimes_of_mem_associatedPrimes hCM hp

end IsCohenMacaulayOfDim
p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

end IsLocalRing
p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

end Unmixedness
p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

section Gates

variable (K : Type) [Field K]

example :
    (⊥ : Ideal K) ∈ associatedPrimes K K ∧
      .some (Module.depth K K) ≤ ringKrullDim (K ⧸ (⊥ : Ideal K)) ∧
      (⊥ : Ideal K) ∈ minimalPrimes K := by
  have hbot : (⊥ : Ideal K) ∈ associatedPrimes K K := by
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
    refine ⟨Ideal.isPrime_bot, 1, ?_⟩
    ext r
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_one]
  refine ⟨hbot, ?_, ?_⟩
  · exact Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes K hbot
  · exact (IsLocalRing.IsCohenMacaulayOfDim.of_field K).mem_minimalPrimes_of_mem_associatedPrimes
      hbot

example :
    ∃ p ∈ associatedPrimes (PowerSeries K) (PowerSeries K),
      .some (Module.depth (PowerSeries K) (PowerSeries K)) ≤
        ringKrullDim (PowerSeries K ⧸ p) := by
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty (PowerSeries K) (PowerSeries K)
  exact ⟨p, hp,
    Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes (PowerSeries K) hp⟩

example {p : Ideal (PowerSeries K)}
    (hp : p ∈ associatedPrimes (PowerSeries K) (PowerSeries K)) :
    p ∈ minimalPrimes (PowerSeries K) :=
  (PowerSeries.isCohenMacaulayOfDim_succ K
    (IsLocalRing.IsCohenMacaulayOfDim.of_field K)).mem_minimalPrimes_of_mem_associatedPrimes hp

end Gates
p2m_reactivate "FermatProofs.S_Module_depth_quotient_eq_depth.DepthRegularRingsAndInertia.PowerSeries"

end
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
