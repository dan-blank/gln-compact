import Mathlib
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.PatchingSystem
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.RegularLocalRingQuotient
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Depth.KrullAssociatedPrimeBound
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Depth.QuotientRing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Depth.RegularElementQuotient
section
namespace FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters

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

p2m_open "IsLocalRing Module.IsLocalRing PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.RingTheory"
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
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

namespace IsLocalRing
p2m_open "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing"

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
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

end IsLocalRing
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

namespace PowerSeries
open PowerSeries

p2m_open "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing"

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
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

section

p2m_open "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.RingTheory"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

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
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

section

p2m_open "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.RingTheory Submodule Pointwise"

noncomputable section

namespace Module
open Module

variable {R : Type*} [CommRing R] [IsLocalRing R]

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

section KrullDim

variable (R) [IsNoetherianRing R]

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia.Module (ringKrullDim_quotient_span_singleton_succ)
theorem ringKrullDim_quotient_span_singleton_of_ringKrullDim_eq {x : R}
    (hxreg : IsSMulRegular R x) (hx : x ∈ maximalIdeal R) {d : ℕ}
    (hd : ringKrullDim R = ((d + 1 : ℕ) : WithBot ℕ∞)) :
    ringKrullDim (R ⧸ Ideal.span {x}) = ((d : ℕ) : WithBot ℕ∞) := by
  have h := ringKrullDim_quotient_span_singleton_succ R hxreg hx
  rw [hd] at h

  have : IsLocalRing (R ⧸ Ideal.span {x}) := RegularQuotientEngine.isLocalRing_quotient_span_singleton _ hx
  have hbot : ringKrullDim (R ⧸ Ideal.span {x}) ≠ ⊥ := ringKrullDim_ne_bot
  have htop : ringKrullDim (R ⧸ Ideal.span {x}) ≠ ⊤ := ringKrullDim_ne_top
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ringKrullDim (R ⧸ Ideal.span {x}) = ((m : ℕ) : WithBot ℕ∞) := by
    cases hk : ringKrullDim (R ⧸ Ideal.span {x}) with
    | bot => exact absurd hk hbot
    | coe e =>
      cases e with
      | top => exact absurd hk htop
      | coe m => exact ⟨m, by norm_cast⟩
  rw [hm] at h ⊢

  rw [← Nat.cast_add_one (R := WithBot ℕ∞) m] at h
  have hmd : m + 1 = d + 1 := by exact_mod_cast h
  have hfin : m = d := by omega
  rw [hfin]

end KrullDim
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

end Module
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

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
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

section

p2m_open "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.RingTheory"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

namespace DepthZeroAssociatedPrime
open DepthZeroAssociatedPrime

example (𝓞 : Type*) [CommRing 𝓞] [IsDomain 𝓞] [IsDiscreteValuationRing 𝓞] :
    Module.depth 𝓞 𝓞 = 1 := by
  exact_mod_cast (IsLocalRing.IsCohenMacaulayOfDim.of_isDiscreteValuationRing 𝓞).depth_eq

example (K : Type*) [Field K] : Module.depth K K = 0 := by
  exact_mod_cast (IsLocalRing.IsCohenMacaulayOfDim.of_field K).depth_eq

end DepthZeroAssociatedPrime
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

section

p2m_open "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.RingTheory Pointwise"

noncomputable section

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

section Unmixedness

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

namespace IsLocalRing
p2m_open "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing"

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
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

end IsLocalRing
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

end Unmixedness
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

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
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

section
p2m_open "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing Submodule FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.Module Function"
open scoped Pointwise
noncomputable section
variable {R : Type*} [CommRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]

namespace QuotSMulTop
open QuotSMulTop

section Bookkeeping

variable (x : R)

@[scoped simp]
theorem mk_smul_mk (r : R) (m : M) :
    (Ideal.Quotient.mk (Ideal.span {x}) r) •
        (Submodule.Quotient.mk m : QuotSMulTop x M) =
      (Submodule.Quotient.mk (r • m) : QuotSMulTop x M) :=
  rfl

scoped instance instModuleFiniteQuotient [Module.Finite R M] :
    Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
  Module.Finite.of_restrictScalars_finite R _ _

end Bookkeeping
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries"

end QuotSMulTop
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

end
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

end
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

section
p2m_open "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.RingTheory"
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
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

end No4PatchingCore
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

end
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

section
p2m_open "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.RingTheory"

namespace No4PatchingCore
open No4PatchingCore

end No4PatchingCore
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

end
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

section
p2m_open "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.RingTheory"
open scoped Pointwise

namespace No4PatchingCore
open No4PatchingCore

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

end No4PatchingCore
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

end
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

section

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 1600000

p2m_open "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.RingTheory Submodule Pointwise"

noncomputable section

namespace IsLocalRing
p2m_open "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing"

def CMUnmixednessHypothesis : Prop :=
  ∀ (S : Type u) [CommRing S] [IsLocalRing S] [IsNoetherianRing S],
    (.some (Module.depth S S) : WithBot ℕ∞) = ringKrullDim S →
    ∀ p ∈ associatedPrimes S S, ringKrullDim (S ⧸ p) = ringKrullDim S

theorem cmUnmixednessHypothesis_of_depth_le_dim
    (h : ∀ (S : Type u) [CommRing S] [IsLocalRing S] [IsNoetherianRing S],
      ∀ p ∈ associatedPrimes S S,
        (.some (Module.depth S S) : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ p)) :
    CMUnmixednessHypothesis.{u} := by
  intro S _ _ _ hCM p hp
  refine le_antisymm (ringKrullDim_quotient_le p) ?_
  calc ringKrullDim S = (.some (Module.depth S S) : WithBot ℕ∞) := hCM.symm
    _ ≤ ringKrullDim (S ⧸ p) := h S p hp

theorem notMem_of_ringKrullDim_quotient_cons_le_zero {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {x : R} {rest : List R}
    (hmem : ∀ y ∈ x :: rest, y ∈ maximalIdeal R)
    (hsop : ringKrullDim (R ⧸ Ideal.ofList (x :: rest)) ≤ 0)
    {p : Ideal R} (hp : p.IsPrime)
    (hpdim : ringKrullDim (R ⧸ p) = ringKrullDim R)
    (hlen : ((rest.length : ℕ) : WithBot ℕ∞) < ringKrullDim R) :
    x ∉ p := by
  classical
  intro hxp
  have : p.IsPrime := hp
  have : IsLocalRing (R ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk p) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective

  set s : Set (R ⧸ p) := {y | y ∈ rest.map (Ideal.Quotient.mk p)} with hs_def

  have hjac : s ⊆ Ring.jacobson (R ⧸ p) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    rintro y' hy'
    rw [hs_def, Set.mem_ofPred_eq, List.mem_map] at hy'
    obtain ⟨y, hy, rfl⟩ := hy'
    intro hu
    exact hmem y (List.mem_cons_of_mem x hy) (IsLocalHom.map_nonunit y hu)

  have hcount := ringKrullDim_le_ringKrullDim_quotient_add_encard s hjac

  have hspan : Ideal.span s = Ideal.map (Ideal.Quotient.mk p) (Ideal.ofList rest) := by
    rw [Ideal.map_ofList]
  have hsup : Ideal.ofList (x :: rest) ≤ p ⊔ Ideal.ofList rest := by
    rw [Ideal.ofList_cons]
    exact sup_le_sup_right (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxp)) _
  have hdq : ringKrullDim ((R ⧸ p) ⧸ Ideal.span s) ≤ 0 := by
    rw [hspan, ringKrullDim_eq_of_ringEquiv
      (DoubleQuot.quotQuotEquivQuotSup p (Ideal.ofList rest))]
    calc ringKrullDim (R ⧸ (p ⊔ Ideal.ofList rest))
        ≤ ringKrullDim (R ⧸ Ideal.ofList (x :: rest)) :=
          ringKrullDim_le_of_surjective (Ideal.Quotient.factor hsup)
            (Ideal.Quotient.factor_surjective hsup)
      _ ≤ 0 := hsop

  have hcard : s.encard ≤ (rest.length : ℕ∞) := by
    rw [hs_def]
    calc ({y | y ∈ rest.map (Ideal.Quotient.mk p)} : Set (R ⧸ p)).encard
        = (((rest.map (Ideal.Quotient.mk p)).toFinset : Set (R ⧸ p))).encard := by
          rw [List.coe_toFinset]
      _ = ((rest.map (Ideal.Quotient.mk p)).toFinset.card : ℕ∞) :=
          Set.encard_coe_eq_coe_finsetCard _
      _ ≤ ((rest.map (Ideal.Quotient.mk p)).length : ℕ∞) := by
          exact_mod_cast List.toFinset_card_le (rest.map (Ideal.Quotient.mk p))
      _ = (rest.length : ℕ∞) := by rw [List.length_map]

  rw [hpdim] at hcount
  have hfinal : ringKrullDim R ≤ ((rest.length : ℕ) : WithBot ℕ∞) := by
    refine hcount.trans ?_
    calc ringKrullDim ((R ⧸ p) ⧸ Ideal.span s) + (s.encard : WithBot ℕ∞)
        ≤ 0 + (((rest.length : ℕ) : ℕ∞) : WithBot ℕ∞) := by
          refine add_le_add hdq ?_
          exact_mod_cast hcard
      _ = ((rest.length : ℕ) : WithBot ℕ∞) := by
          rw [zero_add]
          norm_cast
  exact absurd hfinal (not_le.mpr hlen)

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (Module.depth_eq_of_linearEquiv)
theorem isRegular_of_systemOfParameters_of_cohenMacaulayUnmixedness (hunmix : CMUnmixednessHypothesis.{u}) :
    ∀ (d : ℕ) (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
      (.some (Module.depth R R) : WithBot ℕ∞) = ringKrullDim R →
      ringKrullDim R = (d : WithBot ℕ∞) →
      ∀ xs : List R, xs.length = d →
        (∀ y ∈ xs, y ∈ maximalIdeal R) →
        ringKrullDim (R ⧸ Ideal.ofList xs) = 0 →
        Sequence.IsRegular R xs := by
  intro d
  induction d with
  | zero =>
    intro R _ _ _ hCM hdim xs hlen hmem hsop

    cases xs with
    | nil => exact Sequence.IsRegular.nil R R
    | cons x rest => exact absurd hlen (by simp)
  | succ n IH =>
    intro R _ _ _ hCM hdim xs hlen hmem hsop
    cases xs with
    | nil => exact absurd hlen (by simp)
    | cons x rest =>
    have hrestlen : rest.length = n := by simpa using hlen
    have hxm : x ∈ maximalIdeal R := hmem x (by simp)

    have hdepth : Module.depth R R = ((n + 1 : ℕ) : ℕ∞) := by
      have h := hCM.trans hdim
      exact_mod_cast h

    have hxreg : IsSMulRegular R x := by
      by_contra hcon
      have hx_in : x ∈ {r : R | IsSMulRegular R r}ᶜ := hcon
      rw [← biUnion_associatedPrimes_eq_compl_regular R R] at hx_in
      simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hx_in
      obtain ⟨p, hpass, hxp⟩ := hx_in
      have hpprime : p.IsPrime := hpass.isPrime
      have hpdim : ringKrullDim (R ⧸ p) = ringKrullDim R := hunmix R hCM p hpass
      refine (notMem_of_ringKrullDim_quotient_cons_le_zero hmem (le_of_eq hsop) hpprime hpdim
        ?_) hxp
      rw [hdim, hrestlen]
      exact_mod_cast Nat.lt_succ_self n

    have hloc' : IsLocalRing (R ⧸ Ideal.span {x}) :=
      RegularQuotientEngine.isLocalRing_quotient_span_singleton _ hxm

    have hdim' : ringKrullDim (R ⧸ Ideal.span {x}) = ((n : ℕ) : WithBot ℕ∞) :=
      Module.ringKrullDim_quotient_span_singleton_of_ringKrullDim_eq R hxreg hxm
        (by rw [hdim])

    have hsub : (Ideal.span {x} : Submodule R R) = x • (⊤ : Submodule R R) := by
      rw [← Submodule.ideal_span_singleton_smul]
      simp

    have hdepth' : Module.depth (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x}) = ((n : ℕ) : ℕ∞) := by
      have h1 : Module.depth (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x}) =
          Module.depth R (R ⧸ Ideal.span {x}) :=
        Module.depth_quotient_eq_depth (Ideal.span {x}) (R ⧸ Ideal.span {x})
      have h2 : Module.depth R (R ⧸ Ideal.span {x}) = Module.depth R (QuotSMulTop x R) :=
        Module.depth_eq_of_linearEquiv (Submodule.quotEquivOfEq _ _ hsub)
      have h3 := Module.depth_quotSMulTop_succ_eq R hxm hxreg
      rw [hdepth] at h3
      rw [h1, h2]
      have hcast : ((n + 1 : ℕ) : ℕ∞) = ((n : ℕ) : ℕ∞) + 1 := by push_cast; ring
      rw [hcast] at h3
      exact WithTop.add_right_cancel (by simp : (1 : ℕ∞) ≠ ⊤) h3

    have hCM' : (.some (Module.depth (R ⧸ Ideal.span {x}) (R ⧸ Ideal.span {x})) :
        WithBot ℕ∞) = ringKrullDim (R ⧸ Ideal.span {x}) := by
      rw [hdepth', hdim']
      rfl
    have hlen' : (rest.map (Ideal.Quotient.mk (Ideal.span {x}))).length = n := by
      rw [List.length_map]; exact hrestlen
    have : IsLocalHom (Ideal.Quotient.mk (Ideal.span {x})) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    have hmem' : ∀ y ∈ rest.map (Ideal.Quotient.mk (Ideal.span {x})),
        y ∈ maximalIdeal (R ⧸ Ideal.span {x}) := by
      intro y' hy'
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
      intro hu
      exact hmem y (List.mem_cons_of_mem x hy) (IsLocalHom.map_nonunit y hu)
    have hsop' : ringKrullDim ((R ⧸ Ideal.span {x}) ⧸
        Ideal.ofList (rest.map (Ideal.Quotient.mk (Ideal.span {x})))) = 0 := by
      have hofl : Ideal.ofList (rest.map (Ideal.Quotient.mk (Ideal.span {x}))) =
          Ideal.map (Ideal.Quotient.mk (Ideal.span {x})) (Ideal.ofList rest) :=
        (Ideal.map_ofList _ _).symm
      rw [hofl, ringKrullDim_eq_of_ringEquiv
        (DoubleQuot.quotQuotEquivQuotSup (Ideal.span {x}) (Ideal.ofList rest))]
      rw [show Ideal.span {x} ⊔ Ideal.ofList rest = Ideal.ofList (x :: rest) from
        (Ideal.ofList_cons x rest).symm]
      exact hsop

    have hIH := IH (R ⧸ Ideal.span {x}) hCM' hdim'
      (rest.map (Ideal.Quotient.mk (Ideal.span {x}))) hlen' hmem' hsop'

    refine Sequence.IsRegular.cons' hxreg ?_

    have e' : (R ⧸ Ideal.span {x}) ≃ₗ[R ⧸ Ideal.span {x}] QuotSMulTop x R :=
      LinearEquiv.extendScalarsOfSurjective
        (by rw [Ideal.Quotient.algebraMap_eq]; exact Ideal.Quotient.mk_surjective)
        (Submodule.quotEquivOfEq _ _ hsub)
    exact (LinearEquiv.isRegular_congr e' _).mp hIH


end IsLocalRing
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"
end
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

end
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

section

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 1600000

p2m_open "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.RingTheory Submodule Pointwise"

noncomputable section

namespace IsLocalRing
p2m_open "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing"

variable {R : Type u} [CommRing R] [IsLocalRing R]

theorem cmUnmixednessHypothesis_holds : CMUnmixednessHypothesis.{u} := by
  refine cmUnmixednessHypothesis_of_depth_le_dim ?_
  intro S _ _ _ p hp
  exact Module.depth_le_ringKrullDim_quotient_of_mem_associatedPrimes S hp

end IsLocalRing
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"
end
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

end
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop"

end DepthRegularRingsAndInertia
p2m_reactivate "FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia.QuotSMulTop FermatProofs.S_IsLocalRing_isRegular_of_systemOfParameters.DepthRegularRingsAndInertia"

theorem _root_.IsLocalRing.isRegular_of_systemOfParameters
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hCM : (Module.depth R R : WithBot ℕ∞) = ringKrullDim R)
    {d : ℕ} (hdim : ringKrullDim R = d)
    (xs : List R) (hlen : xs.length = d) (hmem : ∀ y ∈ xs, y ∈ maximalIdeal R)
    (hsop : ringKrullDim (R ⧸ Ideal.ofList xs) = 0) :
    RingTheory.Sequence.IsRegular R xs :=
  DepthRegularRingsAndInertia.IsLocalRing.isRegular_of_systemOfParameters_of_cohenMacaulayUnmixedness
    DepthRegularRingsAndInertia.IsLocalRing.cmUnmixednessHypothesis_holds d R hCM hdim xs hlen hmem hsop
end S_IsLocalRing_isRegular_of_systemOfParameters
end FermatProofs
end
