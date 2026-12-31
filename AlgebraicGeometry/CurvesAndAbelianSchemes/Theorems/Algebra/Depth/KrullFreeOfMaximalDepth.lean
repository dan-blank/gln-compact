import Mathlib
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.PatchingSystem
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CommutativeAlgebra.RegularLocalRingQuotient
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Depth.KrullAssociatedPrimeBound
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Depth.RegularElementQuotient
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.RegularRings.IsDomain
section
namespace FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing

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

p2m_open "IsLocalRing Module.IsLocalRing PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.RingTheory"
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
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

namespace IsLocalRing
p2m_open "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing"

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
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

end IsLocalRing
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

namespace PowerSeries
open PowerSeries

p2m_open "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing"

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
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

section

p2m_open "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.RingTheory"

section DepthCharacterization

variable (R : Type*) [CommRing R] [IsLocalRing R]
variable (M : Type*) [AddCommGroup M] [Module R M]

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (Module.length_le_depth)
lemma Module.depth_pos_of_isSMulRegular {x : R} (hx : x ∈ maximalIdeal R)
    (hreg : IsSMulRegular M x) : 0 < Module.depth R M := by
  have h1 : (1 : ℕ∞) ≤ Module.depth R M := by
    simpa using Module.length_le_depth R M [x]
      ((Sequence.isWeaklyRegular_singleton_iff M x).mpr hreg) (by simpa using hx)
  exact zero_lt_one.trans_le h1

end DepthCharacterization
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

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
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

section

p2m_open "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.RingTheory Submodule Pointwise"

noncomputable section

namespace Module
open Module

variable {R : Type*} [CommRing R] [IsLocalRing R]

p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

end Module
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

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
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

section

p2m_open "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.RingTheory"

p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

namespace DepthZeroAssociatedPrime
open DepthZeroAssociatedPrime

example (𝓞 : Type*) [CommRing 𝓞] [IsDomain 𝓞] [IsDiscreteValuationRing 𝓞] :
    Module.depth 𝓞 𝓞 = 1 := by
  exact_mod_cast (IsLocalRing.IsCohenMacaulayOfDim.of_isDiscreteValuationRing 𝓞).depth_eq

example (K : Type*) [Field K] : Module.depth K K = 0 := by
  exact_mod_cast (IsLocalRing.IsCohenMacaulayOfDim.of_field K).depth_eq

end DepthZeroAssociatedPrime
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

section

p2m_open "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.RingTheory Pointwise"

noncomputable section

p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

section Unmixedness

variable {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

namespace IsLocalRing
p2m_open "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing"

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
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

end IsLocalRing
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

end Unmixedness
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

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
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

section
p2m_open "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing Submodule FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.Module Function"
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

theorem span_le_jacobson_bot [IsLocalRing R] (hx : x ∈ maximalIdeal R) :
    Ideal.span {x} ≤ Ideal.jacobson ⊥ :=
  le_trans (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx))
    (IsLocalRing.maximalIdeal_le_jacobson ⊥)

end Bookkeeping
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

section Engines

variable [IsLocalRing R] (x : R)

theorem span_eq_top_of_span_quotientMk_eq_top [Module.Finite R M]
    (hx : x ∈ maximalIdeal R) {ι : Type*} (m : ι → M)
    (hspan : Submodule.span (R ⧸ Ideal.span {x})
      (Set.range fun i => (Submodule.Quotient.mk (m i) : QuotSMulTop x M)) = ⊤) :
    Submodule.span R (Set.range m) = ⊤ := by

  have h1 : Submodule.span R
      (Set.range fun i => (Submodule.Quotient.mk (m i) : QuotSMulTop x M)) = ⊤ := by
    rw [← Submodule.restrictScalars_span R (R ⧸ Ideal.span {x}) Ideal.Quotient.mk_surjective,
      hspan, Submodule.restrictScalars_top]

  have h2 : (Submodule.span R (Set.range m)).map
      (Submodule.mkQ (x • ⊤ : Submodule R M)) = ⊤ := by
    rw [Submodule.map_span, ← Set.range_comp]
    exact h1

  rw [Submodule.map_mkQ_eq_top] at h2
  refine top_le_iff.mp (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (span_le_jacobson_bot x hx) ?_)
  rw [Submodule.ideal_span_singleton_smul, sup_comm, h2]

theorem linearIndependent_of_quotientMk_linearIndependent [IsNoetherianRing R]
    (hx : x ∈ maximalIdeal R) (hreg : IsSMulRegular M x) {ι : Type*} [Fintype ι] (m : ι → M)
    (hli : LinearIndependent (R ⧸ Ideal.span {x})
      (fun i => (Submodule.Quotient.mk (m i) : QuotSMulTop x M))) :
    LinearIndependent R m := by
  classical

  have hker_le : LinearMap.ker (Fintype.linearCombination R m) ≤
      Ideal.span {x} • LinearMap.ker (Fintype.linearCombination R m) := by
    intro a ha
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at ha

    have hcoeff : ∀ i, Ideal.Quotient.mk (Ideal.span {x}) (a i) = 0 := by
      have h0 : ∑ i, (Ideal.Quotient.mk (Ideal.span {x}) (a i)) •
          (Submodule.Quotient.mk (m i) : QuotSMulTop x M) = 0 := by
        have hterm : ∀ i, (Ideal.Quotient.mk (Ideal.span {x}) (a i)) •
            (Submodule.Quotient.mk (m i) : QuotSMulTop x M)
            = (Submodule.mkQ (x • ⊤ : Submodule R M)) (a i • m i) := fun i => rfl
        simp_rw [hterm, ← map_sum, ha, map_zero]
      exact Fintype.linearIndependent_iff.mp hli _ h0

    have hdvd : ∀ i, x ∣ a i := fun i =>
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (hcoeff i))
    choose c hc using hdvd
    have ha_eq : a = x • c := funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul]; exact hc i

    have hc_ker : c ∈ LinearMap.ker (Fintype.linearCombination R m) := by
      rw [LinearMap.mem_ker]
      apply hreg
      show x • Fintype.linearCombination R m c = x • (0 : M)
      rw [smul_zero, ← map_smul, ← ha_eq]
      exact ha

    rw [ha_eq]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) hc_ker

  have hker : LinearMap.ker (Fintype.linearCombination R m) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) _
      (IsNoetherian.noetherian _) hker_le (span_le_jacobson_bot x hx)

  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hg_ker : g ∈ LinearMap.ker (Fintype.linearCombination R m) := by
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply]
    exact hg
  rw [hker, Submodule.mem_bot] at hg_ker
  exact congrFun hg_ker i

end Engines
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

section Main

variable [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M] (x : R)

theorem exists_basis_lift (hx : x ∈ maximalIdeal R) (hreg : IsSMulRegular M x)
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) :
    ∃ b' : Module.Basis ι R M,
      ∀ i, (Submodule.Quotient.mk (b' i) : QuotSMulTop x M) = b i := by

  choose m hm using fun i =>
    Submodule.Quotient.mk_surjective (x • ⊤ : Submodule R M) (b i)

  have hmk_eq : (fun i => (Submodule.Quotient.mk (m i) : QuotSMulTop x M)) = ⇑b := funext hm

  have hli : LinearIndependent (R ⧸ Ideal.span {x})
      (fun i => (Submodule.Quotient.mk (m i) : QuotSMulTop x M)) := by
    rw [hmk_eq]; exact b.linearIndependent
  have hspan : Submodule.span (R ⧸ Ideal.span {x})
      (Set.range fun i => (Submodule.Quotient.mk (m i) : QuotSMulTop x M)) = ⊤ := by
    rw [hmk_eq]; exact b.span_eq

  have hli' : LinearIndependent R m :=
    linearIndependent_of_quotientMk_linearIndependent x hx hreg m hli
  have hspan' : Submodule.span R (Set.range m) = ⊤ :=
    span_eq_top_of_span_quotientMk_eq_top x hx m hspan

  refine ⟨Module.Basis.mk hli' hspan'.ge, fun i => ?_⟩
  rw [Module.Basis.mk_apply]
  exact hm i

end Main
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries"

end QuotSMulTop
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

section MainTheorems

variable [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M]

theorem Module.free_of_quotSMulTop_free (x : R) (hx : x ∈ IsLocalRing.maximalIdeal R)
    (hreg : IsSMulRegular M x)
    (hfree : Module.Free (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) :
    Module.Free R M := by
  have := hfree

  have : Fintype (Module.Free.ChooseBasisIndex (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) :=
    Module.Free.ChooseBasisIndex.fintype _ _
  obtain ⟨b', -⟩ := QuotSMulTop.exists_basis_lift x hx hreg
    (Module.Free.chooseBasis (R ⧸ Ideal.span {x}) (QuotSMulTop x M))
  exact Module.Free.of_basis b'

theorem Module.free_of_quotSMulTop_free_of_regular_param (x : R)
    (hx : x ∈ IsLocalRing.maximalIdeal R) (_hx2 : x ∉ (IsLocalRing.maximalIdeal R) ^ 2)
    (_hregR : IsSMulRegular R x) (hregM : IsSMulRegular M x)
    (hfree : Module.Free (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) :
    Module.Free R M :=
  Module.free_of_quotSMulTop_free x hx hregM hfree

end MainTheorems
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

end
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

end
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

section
p2m_open "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.RingTheory"
open scoped Pointwise

namespace No4PatchingCore
open No4PatchingCore

section QuotientInfrastructure

variable {R : Type u} [CommRing R]


theorem isScalarTower_quotient_span_singleton {M : Type v} [AddCommGroup M] [Module R M]
    (x : R) : IsScalarTower R (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
  IsScalarTower.of_algebraMap_smul fun r m => by
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rfl

theorem moduleFinite_quotient_span_singleton {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (x : R) :
    Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x M) := by
  have := isScalarTower_quotient_span_singleton (R := R) (M := M) x
  exact Module.Finite.of_restrictScalars_finite R _ _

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
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

section BaseCase

variable (R : Type u) [CommRing R] [IsRegularLocalRing R]

theorem isField_of_spanFinrank_maximalIdeal_eq_zero
    (hn : (maximalIdeal R).spanFinrank = 0) : IsField R :=
  IsLocalRing.isField_iff_maximalIdeal_eq.mpr
    ((Submodule.spanFinrank_eq_zero_iff_eq_bot
      ((maximalIdeal R).fg_of_isNoetherianRing)).mp hn)

variable (M : Type v) [AddCommGroup M] [Module R M]

theorem free_of_spanFinrank_maximalIdeal_eq_zero
    (hn : (maximalIdeal R).spanFinrank = 0) : Module.Free R M := by
  let : Field R := (isField_of_spanFinrank_maximalIdeal_eq_zero R hn).toField
  exact Module.Free.of_divisionRing R M

end BaseCase
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

section Exchange

variable (R : Type u) [CommRing R]

variable [IsRegularLocalRing R]

theorem isRegularLocalRing_quotient_span_singleton
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2)
    (hxreg : IsSMulRegular R x) [IsLocalRing (R ⧸ Ideal.span {x})] :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) ∧
      (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 =
        (maximalIdeal R).spanFinrank := by

  obtain ⟨S, hxS, hSfin, hScard, hSspan⟩ :=
    RegularQuotientEngine.exists_span_eq_maximalIdeal_ncard_le R hx hx2

  have hmax' : (maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span {x})) =
      maximalIdeal (R ⧸ Ideal.span {x}) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hmkx : (Ideal.Quotient.mk (Ideal.span {x})) x = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have hmap : (maximalIdeal R).map (Ideal.Quotient.mk (Ideal.span {x})) =
      Ideal.span ((Ideal.Quotient.mk (Ideal.span {x})) '' (S \ {x})) := by
    rw [← hSspan, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨y, hy, rfl⟩
      by_cases hyx : y = x
      · subst hyx
        rw [SetLike.mem_coe, hmkx]
        exact Submodule.zero_mem _
      · exact Ideal.subset_span ⟨y, ⟨hy, hyx⟩, rfl⟩
    · exact Ideal.span_mono (Set.image_mono Set.sdiff_subset)

  have hsf_le : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 ≤
      (maximalIdeal R).spanFinrank := by
    have h1 : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ (S \ {x}).ncard := by
      rw [← hmax', hmap]
      exact le_trans
        (Submodule.spanFinrank_span_le_ncard_of_finite ((hSfin.sdiff).image _))
        (Set.ncard_image_le hSfin.sdiff)
    have h2 : (S \ {x}).ncard + 1 = S.ncard :=
      Set.ncard_sdiff_singleton_add_one hxS hSfin
    omega

  have hkrull : ringKrullDim (R ⧸ Ideal.span {x}) ≤
      ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) :=
    ringKrullDim_le_spanFinrank_maximalIdeal _
  have hdrop : ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hxreg hx
  have hregR : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal

  have hsqueeze : (maximalIdeal R).spanFinrank ≤
      (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 := by
    have hcalc : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤
        (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) := by
      rw [hregR, ← hdrop]
      calc ringKrullDim (R ⧸ Ideal.span {x}) + 1
          ≤ ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) + 1 :=
            add_le_add hkrull le_rfl
        _ = (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) := by
            push_cast
            ring
    exact_mod_cast hcalc
  have hkey : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 =
      (maximalIdeal R).spanFinrank := by omega

  obtain ⟨d, hd⟩ := RegularQuotientEngine.exists_ringKrullDim_eq_natCast (R ⧸ Ideal.span {x})
  have hd1 : (d : ℕ) + 1 = (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 := by
    have hcast : ((d + 1 : ℕ) : WithBot ℕ∞) =
        (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) := by
      have h5 : ringKrullDim (R ⧸ Ideal.span {x}) + 1 =
          (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) := by
        rw [hdrop, ← hregR]
        exact_mod_cast congrArg (Nat.cast : ℕ → WithBot ℕ∞) hkey.symm
      rw [hd] at h5
      rw [← h5]
      push_cast
      ring
    exact_mod_cast hcast
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_, hkey⟩
  rw [hd]
  have : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = d := by omega
  exact_mod_cast this.le

end Exchange
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

section Carriers

def JointRegularElementSelection : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M],
    0 < Module.depth R M → 0 < ringKrullDim R →
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ IsSMulRegular R x ∧ IsSMulRegular M x

def DepthDropQuotient : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    (x : R), x ∈ maximalIdeal R → IsSMulRegular R x → IsSMulRegular M x →
    ∀ [IsLocalRing (R ⧸ Ideal.span {x})],
    Module.depth (R ⧸ Ideal.span {x}) (QuotSMulTop x M) + 1 = Module.depth R M

def QuotientInductionStep : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M]
    (x : R), x ∈ maximalIdeal R → x ∉ maximalIdeal R ^ 2 →
    IsSMulRegular R x → IsSMulRegular M x →
    Module.Free (R ⧸ Ideal.span {x}) (QuotSMulTop x M) →
    Module.Free R M

end Carriers
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

section Assembly

theorem free_of_depth_eq_ringKrullDim_aux
    (hsel : JointRegularElementSelection.{u, v})
    (hdrop : DepthDropQuotient.{u, v})
    (hstep : QuotientInductionStep.{u, v}) :
    ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R]
      (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M],
      (maximalIdeal R).spanFinrank = n →
      .some (Module.depth R M) = ringKrullDim R → Module.Free R M := by
  intro n
  induction n with
  | zero =>

    intro R _ _ M _ _ _ hn _
    exact free_of_spanFinrank_maximalIdeal_eq_zero R M hn
  | succ n IH =>
    intro R _ _ M _ _ _ hn H

    have hdim : ringKrullDim R = ((n + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R), hn]

    rcases subsingleton_or_nontrivial M with hM | hM
    · exact Module.Free.of_subsingleton R M

    have hdepth : Module.depth R M = ((n + 1 : ℕ) : ℕ∞) := by
      have h1 : (.some (Module.depth R M) : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) :=
        H.trans hdim
      exact_mod_cast h1
    have hdepth_pos : 0 < Module.depth R M := by
      rw [hdepth]
      exact_mod_cast Nat.succ_pos n
    have hdim_pos : 0 < ringKrullDim R := by
      rw [hdim]
      exact_mod_cast Nat.succ_pos n

    obtain ⟨x, hx_mem, hx_sq, hxR, hxM⟩ := hsel R M hdepth_pos hdim_pos

    have hloc : IsLocalRing (R ⧸ Ideal.span {x}) :=
      RegularQuotientEngine.isLocalRing_quotient_span_singleton _ hx_mem
    have : IsScalarTower R (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
      isScalarTower_quotient_span_singleton x
    have : Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
      moduleFinite_quotient_span_singleton x

    obtain ⟨hreg', hsf'⟩ := isRegularLocalRing_quotient_span_singleton R hx_mem hx_sq hxR
    have := hreg'
    have hsf'n : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = n := by
      rw [hn] at hsf'
      omega

    have hdd := hdrop R M x hx_mem hxR hxM
    have hdepth' : Module.depth (R ⧸ Ideal.span {x}) (QuotSMulTop x M) = (n : ℕ∞) := by
      rw [hdepth] at hdd
      have hcast : ((n + 1 : ℕ) : ℕ∞) = ((n : ℕ) : ℕ∞) + 1 := by push_cast; ring
      rw [hcast] at hdd
      exact WithTop.add_right_cancel (by simp : (1 : ℕ∞) ≠ ⊤) hdd

    have hH' : (.some (Module.depth (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) : WithBot ℕ∞) =
        ringKrullDim (R ⧸ Ideal.span {x}) := by
      rw [hdepth', ← IsRegularLocalRing.spanFinrank_maximalIdeal
        (R := R ⧸ Ideal.span {x}), hsf'n]
      rfl
    have hfree' : Module.Free (R ⧸ Ideal.span {x}) (QuotSMulTop x M) :=
      IH (R ⧸ Ideal.span {x}) (QuotSMulTop x M) hsf'n hH'

    exact hstep R M x hx_mem hx_sq hxR hxM hfree'

theorem free_of_depth_eq_ringKrullDim
    (hsel : JointRegularElementSelection.{u, v})
    (hdrop : DepthDropQuotient.{u, v})
    (hstep : QuotientInductionStep.{u, v})
    (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (H : .some (Module.depth R M) = ringKrullDim R) : Module.Free R M :=
  free_of_depth_eq_ringKrullDim_aux hsel hdrop hstep
    ((maximalIdeal R).spanFinrank) R M rfl H

end Assembly
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

section DepthConsequencesWire

theorem quotientInductionStep_holds : QuotientInductionStep.{u, v} := by
  intro R _ _ _ M _ _ _ _ x hx hx2 hxR hxM hfree
  exact Module.free_of_quotSMulTop_free_of_regular_param x hx hx2 hxR hxM hfree

def RegularPositiveDepth : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R],
    0 < ringKrullDim R → 0 < Module.depth R R

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (Module.exists_isSMulRegular_and_isSMulRegular_of_depth_pos)
theorem jointRegularElementSelection_of_regularPositiveDepth
    (hbridge : RegularPositiveDepth.{u}) : JointRegularElementSelection.{u, v} := by
  intro R _ _ M _ _ _ _ hdepthM hdim
  exact Module.exists_isSMulRegular_and_isSMulRegular_of_depth_pos R M
    (hbridge R hdim) hdepthM

theorem free_of_depth_eq_ringKrullDim_of_landed_siblings
    (hbridge : RegularPositiveDepth.{u})
    (hdrop : DepthDropQuotient.{u, v})
    (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (H : .some (Module.depth R M) = ringKrullDim R) : Module.Free R M :=
  free_of_depth_eq_ringKrullDim
    (jointRegularElementSelection_of_regularPositiveDepth hbridge)
    hdrop quotientInductionStep_holds R M H

end DepthConsequencesWire
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

end No4PatchingCore
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

end
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

section
p2m_open "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.RingTheory"

namespace No4PatchingCore
open No4PatchingCore

open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (Module.depth_quotient_quotSMulTop_succ_eq)
theorem depthDropQuotient_holds : DepthDropQuotient.{u, v} := by
  intro R _ _ _ M _ _ _ _ x hx _hxR hxM _
  exact Module.depth_quotient_quotSMulTop_succ_eq M hx hxM

end No4PatchingCore
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

end
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

section
p2m_open "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.RingTheory"
open scoped Pointwise

namespace No4PatchingCore
open No4PatchingCore

p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

section PositiveDepth

theorem depth_self_pos_of_isRegularLocalRing (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (hdim : 0 < ringKrullDim R) : 0 < Module.depth R R := by
  have : IsDomain R := IsRegularLocalRing.isDomain R
  obtain ⟨y, hym, hy0⟩ := (Submodule.ne_bot_iff _).mp
    (FermatProofs.S_IsRegularLocalRing_isDomain.RegularLocalRingBasic.maximalIdeal_ne_bot_of_ringKrullDim_pos R hdim)
  refine Module.depth_pos_of_isSMulRegular R R hym ?_
  intro a b hab
  exact mul_left_cancel₀ hy0 (by simpa only [smul_eq_mul] using hab)

theorem regularPositiveDepth_holds : RegularPositiveDepth.{u} := by
  intro R _ _ hdim
  exact depth_self_pos_of_isRegularLocalRing R hdim

end PositiveDepth
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

section Unconditional

theorem free_of_depth_eq_ringKrullDim_unconditional
    (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (H : .some (Module.depth R M) = ringKrullDim R) : Module.Free R M :=
  free_of_depth_eq_ringKrullDim_of_landed_siblings regularPositiveDepth_holds.{u}
    depthDropQuotient_holds.{u, v} R M H

end Unconditional
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

end No4PatchingCore
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

end
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop"

end DepthRegularRingsAndInertia
p2m_reactivate "FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.QuotSMulTop FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia"

theorem _root_.Module.free_of_depth_eq_ringKrullDim_of_isRegularLocalRing
    (R : Type*) [CommRing R] [IsRegularLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (H : (Module.depth R M : WithBot ℕ∞) = ringKrullDim R) : Module.Free R M :=
  DepthRegularRingsAndInertia.No4PatchingCore.free_of_depth_eq_ringKrullDim_unconditional R M H
end S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing
end FermatProofs
end
