import Mathlib
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.PatchingSystem
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Depth.KrullAssociatedPrimeBound
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Depth.KrullFreeOfMaximalDepth
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Depth.QuotientRing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Depth.RegularElementQuotient
section
namespace FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim

open IsLocalRing RingTheory

namespace DepthRegularRingsAndInertia

universe u v

open IsLocalRing RingTheory RingTheory.Sequence Module

section

variable (R S M : Type*) [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
variable [AddCommGroup M] [Module R M] [Module S M] [Algebra R S] [IsScalarTower R S M]
variable [IsLocalHom (algebraMap R S)]

p2m_open "IsLocalRing Module.IsLocalRing RingTheory Module RingTheory.Sequence"

noncomputable section

scoped instance instSubsingletonQuotientOfSubsingleton [Subsingleton M] (N : Submodule R M) : Subsingleton (M ⧸ N) :=
  Function.Surjective.subsingleton N.mkQ_surjective

@[stacks 00LK]
lemma Module.depth_le_krullDim_support [Nontrivial M] [Module.Finite R M] :
    .some (Module.depth R M) ≤ Order.krullDim (Module.support R M) :=
  _root_.FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia.Module.depth_le_krullDim_support R M

end

end

section

p2m_open "IsLocalRing Module.IsLocalRing PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.RingTheory"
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
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

namespace IsLocalRing
p2m_open "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing"

variable (R : Type*) [CommRing R] [IsLocalRing R]

def IsCohenMacaulayOfDim (d : ℕ) : Prop :=
  ringKrullDim R = d ∧ Module.depth R R = d

namespace IsCohenMacaulayOfDim
open IsCohenMacaulayOfDim

variable {R} {d : ℕ}

lemma ringKrullDim_eq (h : IsCohenMacaulayOfDim R d) : ringKrullDim R = d := h.1

lemma depth_eq (h : IsCohenMacaulayOfDim R d) : Module.depth R R = d := h.2

lemma Module.depth_le_depth_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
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

lemma of_ringEquiv {S : Type*} [CommRing S] [IsLocalRing S] (e : R ≃+* S)
    (h : IsCohenMacaulayOfDim R d) : IsCohenMacaulayOfDim S d := by
  refine ⟨(ringKrullDim_eq_of_ringEquiv e).symm.trans h.1, le_antisymm ?_ ?_⟩
  · exact (Module.depth_le_depth_of_ringEquiv e.symm).trans (le_of_eq h.2)
  · exact (le_of_eq h.2.symm).trans (Module.depth_le_depth_of_ringEquiv e)

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (Module.depth_le_dim)
lemma of_field (K : Type*) [Field K] : IsCohenMacaulayOfDim K 0 := by
  refine ⟨by rw [ringKrullDim_eq_zero_of_field K]; rfl, le_antisymm ?_ (by simp)⟩
  have h := Module.depth_le_dim K K
  rw [ringKrullDim_eq_zero_of_field K] at h
  exact_mod_cast h

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (Module.length_le_depth)
lemma of_isDiscreteValuationRing (𝓞 : Type*) [CommRing 𝓞] [IsDomain 𝓞]
    [IsDiscreteValuationRing 𝓞] : IsCohenMacaulayOfDim 𝓞 1 := by
  have hdim : ringKrullDim 𝓞 = 1 :=
    IsPrincipalIdealRing.ringKrullDim_eq_one 𝓞 (IsDiscreteValuationRing.not_isField 𝓞)
  refine ⟨by exact_mod_cast hdim, le_antisymm ?_ ?_⟩
  · have h := Module.depth_le_dim 𝓞 𝓞
    rw [hdim] at h
    exact_mod_cast h
  ·
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝓞
    have hreg : Sequence.IsWeaklyRegular 𝓞 [π] := by
      rw [show [π] = π :: ([] : List 𝓞) from rfl, Sequence.isWeaklyRegular_cons_iff]
      refine ⟨fun a b h ↦ mul_left_cancel₀ hπ.ne_zero ?_,
        (Sequence.isWeaklyRegular_iff_Fin _ _).mpr (fun i ↦ i.elim0)⟩
      simpa only [smul_eq_mul] using h
    have hmem : ∀ r ∈ [π], r ∈ maximalIdeal 𝓞 := by
      intro r hr
      rw [List.mem_singleton] at hr
      subst hr
      rw [hπ.maximalIdeal_eq]
      exact Ideal.subset_span rfl
    simpa using Module.length_le_depth 𝓞 𝓞 [π] hreg hmem

end IsCohenMacaulayOfDim
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end IsLocalRing
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

namespace PowerSeries
open PowerSeries

p2m_open "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing"

variable (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (Module.depth_le_dim)
open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia.PowerSeries (natCast_succ_le_depth ringKrullDim_powerSeries)
theorem isCohenMacaulayOfDim_succ {d : ℕ} (h : IsCohenMacaulayOfDim R d) :
    IsCohenMacaulayOfDim R⟦X⟧ (d + 1) := by
  have hdim : ringKrullDim R⟦X⟧ = ((d + 1 : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_powerSeries, h.ringKrullDim_eq]
    push_cast
    rfl
  refine ⟨hdim, le_antisymm ?_ ?_⟩
  · have hle := Module.depth_le_dim R⟦X⟧ R⟦X⟧
    rw [hdim] at hle
    exact_mod_cast hle
  · exact natCast_succ_le_depth R (le_of_eq h.depth_eq.symm)

end PowerSeries
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

section

p2m_open "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.RingTheory"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (Module.exists_isSMulRegular_and_isSMulRegular_of_depth_pos)
theorem IsLocalRing.IsCohenMacaulayOfDim.exists_isSMulRegular_and_isSMulRegular
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {d : ℕ}
    (hCM : IsCohenMacaulayOfDim R d)
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hd : 0 < d) (hM : 0 < Module.depth R M) :
    ∃ x ∈ maximalIdeal R,
      x ∉ (maximalIdeal R) ^ 2 ∧ IsSMulRegular R x ∧ IsSMulRegular M x := by
  refine Module.exists_isSMulRegular_and_isSMulRegular_of_depth_pos R M ?_ hM
  rw [hCM.depth_eq]
  exact_mod_cast hd

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (IsLocalRing.exists_isSMulRegular_and_isSMulRegular_of_isDiscreteValuationRing)
example (𝓞 : Type*) [CommRing 𝓞] [IsDomain 𝓞] [IsDiscreteValuationRing 𝓞] :
    ∃ x ∈ maximalIdeal 𝓞,
      x ∉ (maximalIdeal 𝓞) ^ 2 ∧ IsSMulRegular 𝓞 x ∧ IsSMulRegular 𝓞 x := by
  refine IsLocalRing.exists_isSMulRegular_and_isSMulRegular_of_isDiscreteValuationRing 𝓞 𝓞 ?_
  rw [(IsCohenMacaulayOfDim.of_isDiscreteValuationRing 𝓞).depth_eq]
  exact_mod_cast Nat.one_pos

end
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

section

p2m_open "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.RingTheory Submodule Pointwise"

noncomputable section

namespace Module
open Module

variable {R : Type*} [CommRing R] [IsLocalRing R]

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

section QuotientForm

variable [IsNoetherianRing R]
variable (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia.Module (depth_quotient_quotSMulTop_succ_eq)
theorem depth_quotient_self_succ_eq {x : R} [IsLocalRing (R ⧸ Ideal.span {x})]
    (hx : x ∈ maximalIdeal R) (hxreg : IsSMulRegular R x) :
    Module.depth (R ⧸ Ideal.span {x}) (QuotSMulTop x R) + 1 = Module.depth R R :=
  depth_quotient_quotSMulTop_succ_eq R hx hxreg

end QuotientForm
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end Module
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

section DepthExamples

variable (K : Type) [Field K]

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (PowerSeries.X_mem_maximalIdeal PowerSeries.isSMulRegular_X)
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
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

section

p2m_open "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.RingTheory"

section Characterization

variable (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (Module.exists_mem_maximalIdeal_isSMulRegular_isSMulRegular)
lemma Module.exists_isSMulRegular_of_notMem_associatedPrimes
    (h : maximalIdeal R ∉ associatedPrimes R M) :
    ∃ x ∈ maximalIdeal R, IsSMulRegular M x := by
  have h' : ¬ IsAssociatedPrime (maximalIdeal R) M := fun hip =>
    h (AssociatedPrimes.mem_iff.mpr hip)
  obtain ⟨z, hz, hreg, -⟩ :=
    Module.exists_mem_maximalIdeal_isSMulRegular_isSMulRegular M M h' h'
  exact ⟨z, hz, hreg⟩

open FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia (Module.depth_pos_of_isSMulRegular)
lemma Module.depth_pos_of_maximalIdeal_notMem_associatedPrimes
    (h : maximalIdeal R ∉ associatedPrimes R M) : 0 < Module.depth R M := by
  obtain ⟨x, hx, hreg⟩ := Module.exists_isSMulRegular_of_notMem_associatedPrimes R M h
  exact Module.depth_pos_of_isSMulRegular R M hx hreg

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (Module.maximalIdeal_notMem_associatedPrimes_of_depth_pos)
theorem Module.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes :
    Module.depth R M = 0 ↔ maximalIdeal R ∈ associatedPrimes R M := by
  constructor
  · intro h0
    by_contra hnot
    exact absurd h0
      (Module.depth_pos_of_maximalIdeal_notMem_associatedPrimes R M hnot).ne'
  · intro hmem
    by_contra hne
    have hpos : 0 < Module.depth R M :=
      zero_lt_one.trans_le (ENat.one_le_iff_ne_zero.mpr hne)
    exact Module.maximalIdeal_notMem_associatedPrimes_of_depth_pos R M hpos hmem

end Characterization
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

namespace DepthZeroAssociatedPrime
open DepthZeroAssociatedPrime

example (𝓞 : Type*) [CommRing 𝓞] [IsDomain 𝓞] [IsDiscreteValuationRing 𝓞] :
    Module.depth 𝓞 𝓞 = 1 := by
  exact_mod_cast (IsLocalRing.IsCohenMacaulayOfDim.of_isDiscreteValuationRing 𝓞).depth_eq

theorem field_maximalIdeal_mem_associatedPrimes (K : Type*) [Field K] :
    maximalIdeal K ∈ associatedPrimes K K := by
  rw [IsLocalRing.maximalIdeal_eq_bot, AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  refine ⟨Ideal.isPrime_bot, 1, ?_⟩
  ext r
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_one]

theorem field_depth_eq_zero (K : Type*) [Field K] : Module.depth K K = 0 :=
  (Module.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes K K).mpr
    (field_maximalIdeal_mem_associatedPrimes K)

example (K : Type*) [Field K] : Module.depth K K = 0 := by
  exact_mod_cast (IsLocalRing.IsCohenMacaulayOfDim.of_field K).depth_eq

end DepthZeroAssociatedPrime
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

section

p2m_open "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.RingTheory Pointwise"

noncomputable section

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

section Unmixedness

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

namespace IsLocalRing
p2m_open "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing"

namespace IsCohenMacaulayOfDim
open IsCohenMacaulayOfDim

theorem ringKrullDim_quotient_eq_of_mem_associatedPrimes {d : ℕ}
    (hCM : IsCohenMacaulayOfDim R d) {p : Ideal R}
    (hp : p ∈ associatedPrimes R R) :
    ringKrullDim (R ⧸ p) = ringKrullDim R := by
  refine le_antisymm (ringKrullDim_quotient_le p) ?_
  have h1 := Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes R hp
  rw [hCM.depth_eq] at h1
  rw [hCM.ringKrullDim_eq]
  exact h1

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (ringKrullDim_quotient_succ_le_of_lt)
theorem mem_minimalPrimes_of_mem_associatedPrimes {d : ℕ}
    (hCM : IsCohenMacaulayOfDim R d) {p : Ideal R}
    (hp : p ∈ associatedPrimes R R) :
    p ∈ minimalPrimes R := by
  have hp' : IsAssociatedPrime p R := hp
  have hprime : p.IsPrime := hp'.isPrime
  rw [minimalPrimes_eq_minimals]
  refine ⟨hprime, ?_⟩
  intro q hq hqp

  by_contra hpq
  have hlt : q < p := lt_of_le_of_ne hqp fun h => hpq (le_of_eq h.symm)

  have hdrop : ringKrullDim (R ⧸ p) + 1 ≤ ringKrullDim (R ⧸ q) :=
    ringKrullDim_quotient_succ_le_of_lt hlt

  rw [hCM.ringKrullDim_quotient_eq_of_mem_associatedPrimes hp, hCM.ringKrullDim_eq] at hdrop
  have hub : ringKrullDim (R ⧸ q) ≤ ringKrullDim R := ringKrullDim_quotient_le q
  rw [hCM.ringKrullDim_eq] at hub
  have hcontra : ((d : ℕ) : WithBot ℕ∞) + 1 ≤ ((d : ℕ) : WithBot ℕ∞) := hdrop.trans hub
  exact absurd (ENat.WithBot.add_one_le_iff.mp hcontra) (lt_irrefl _)

end IsCohenMacaulayOfDim
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end IsLocalRing
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end Unmixedness
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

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
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

section
p2m_open "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing Submodule FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.Module Function"
open scoped Pointwise
noncomputable section
variable {R : Type*} [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]

namespace QuotSMulTop
open QuotSMulTop

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end QuotSMulTop
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

end
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

end
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

section
p2m_open "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.RingTheory"
open scoped Pointwise

namespace No4PatchingCore
open No4PatchingCore

section QuotientInfrastructure

variable {R : Type u} [CommRing R]


theorem nontrivial_quotSMulTop_of_mem_maximalIdeal [IsLocalRing R] {M : Type v}
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M] {x : R}
    (hx : x ∈ maximalIdeal R) : Nontrivial (QuotSMulTop x M) := by
  apply Submodule.Quotient.nontrivial_iff.2
  rw [← Submodule.ideal_span_singleton_smul, ne_comm]
  apply Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
  refine le_trans ?_ (maximalIdeal_le_jacobson _)
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact hx

end QuotientInfrastructure
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

end No4PatchingCore
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

end
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

section
p2m_open "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.RingTheory"

namespace No4PatchingCore
open No4PatchingCore

end No4PatchingCore
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

end
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

section
p2m_open "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.RingTheory"
open scoped Pointwise

namespace No4PatchingCore
open No4PatchingCore

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

section Unconditional

open FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.No4PatchingCore (JointRegularElementSelection jointRegularElementSelection_of_regularPositiveDepth regularPositiveDepth_holds)
theorem jointRegularElementSelection_holds : JointRegularElementSelection.{u, v} :=
  jointRegularElementSelection_of_regularPositiveDepth regularPositiveDepth_holds.{u}

end Unconditional
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

end No4PatchingCore
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

end
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop"

end DepthRegularRingsAndInertia
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.QuotSMulTop FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia"

p2m_open "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.No4PatchingCore FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.Module FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.DepthZeroAssociatedPrime IsLocalRing FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.IsLocalRing"
open scoped Pointwise

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia.Module (depth_eq_of_linearEquiv)
open FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.No4PatchingCore (depth_self_pos_of_isRegularLocalRing isField_of_spanFinrank_maximalIdeal_eq_zero isRegularLocalRing_quotient_span_singleton)
theorem cohenMacaulay_depth_eq_spanFinrank_of_regular :
    ∀ (d : ℕ) (R : Type*) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = d → Module.depth R R = (d : ℕ∞) := by
  intro d
  induction d with
  | zero =>
    intro R _ _ h0
    have hfield := isField_of_spanFinrank_maximalIdeal_eq_zero R h0
    let : Field R := hfield.toField
    exact_mod_cast field_depth_eq_zero R
  | succ d ih =>
    intro R _ _ hsucc
    have hdim : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hsucc]
    have hpos : (0 : WithBot ℕ∞) < ringKrullDim R := by
      rw [hdim]; exact_mod_cast Nat.succ_pos d
    have hdepth_pos : 0 < Module.depth R R :=
      depth_self_pos_of_isRegularLocalRing R hpos
    obtain ⟨x, hxm, hxm2, hxR, _⟩ :=
      jointRegularElementSelection_holds R R hdepth_pos hpos
    have hspan_ne : Ideal.span {x} ≠ (⊤ : Ideal R) :=
      ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm))
    have : Nontrivial (R ⧸ Ideal.span {x}) := by
      rw [← not_subsingleton_iff_nontrivial, Ideal.Quotient.subsingleton_iff]
      exact hspan_ne
    have : IsLocalRing (R ⧸ Ideal.span {x}) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
    obtain ⟨hregQ, hsf⟩ := isRegularLocalRing_quotient_span_singleton R hxm hxm2 hxR
    have hsfQ : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = d := by omega
    have hihQ := ih (R ⧸ Ideal.span {x}) hsfQ
    have hstep := depth_quotient_self_succ_eq (R := R) hxm hxR

    have heq : Module.depth (R ⧸ Ideal.span {x}) (QuotSMulTop x R) =
        Module.depth (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x}) := by
      rw [Module.depth_quotient_eq_depth (R := R) (Ideal.span {x}) (QuotSMulTop x R),
          Module.depth_quotient_eq_depth (R := R) (Ideal.span {x}) (R ⧸ Ideal.span {x})]
      exact depth_eq_of_linearEquiv
        (Submodule.quotEquivOfEq _ _ (by rw [← Submodule.ideal_span_singleton_smul]; simp))
    rw [heq, hihQ] at hstep
    rw [← hstep]; push_cast; ring

theorem _root_.IsRegularLocalRing.depth_self_eq_ringKrullDim
    (R : Type*) [CommRing R] [IsNoetherianRing R] [IsRegularLocalRing R] :
    (Module.depth R R : WithBot ℕ∞) = ringKrullDim R := by
  have h := cohenMacaulay_depth_eq_spanFinrank_of_regular (maximalIdeal R).spanFinrank R rfl
  rw [h, ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)]
  norm_cast
end S_IsRegularLocalRing_depth_self_eq_ringKrullDim
end FermatProofs
end
