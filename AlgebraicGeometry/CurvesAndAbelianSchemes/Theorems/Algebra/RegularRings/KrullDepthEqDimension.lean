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
open FermatProofs.S_Module_depth_le_ringKrullDim_quotient_of_mem_associatedPrimes.DepthRegularRingsAndInertia (Module.length_le_depth)
end IsCohenMacaulayOfDim
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end IsLocalRing
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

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

theorem field_maximalIdeal_mem_associatedPrimes (K : Type*) [Field K] :
    maximalIdeal K ∈ associatedPrimes K K := by
  rw [IsLocalRing.maximalIdeal_eq_bot, AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  refine ⟨Ideal.isPrime_bot, 1, ?_⟩
  ext r
  rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_one]

theorem field_depth_eq_zero (K : Type*) [Field K] : Module.depth K K = 0 :=
  (Module.depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes K K).mpr
    (field_maximalIdeal_mem_associatedPrimes K)

end DepthZeroAssociatedPrime
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

section
p2m_open "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.IsLocalRing Module.IsLocalRing FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.RingTheory"
open scoped Pointwise

namespace No4PatchingCore
open No4PatchingCore

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

section Unconditional

open FermatProofs.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.DepthRegularRingsAndInertia.No4PatchingCore (JointRegularElementSelection jointRegularElementSelection_of_regularPositiveDepth regularPositiveDepth_holds)
theorem jointRegularElementSelection_holds : JointRegularElementSelection.{u, v} :=
  jointRegularElementSelection_of_regularPositiveDepth regularPositiveDepth_holds.{u}

end Unconditional
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end No4PatchingCore
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries"

end DepthRegularRingsAndInertia
p2m_reactivate "FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia.PowerSeries FermatProofs.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.DepthRegularRingsAndInertia"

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
