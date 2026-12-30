import Mathlib
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
section
namespace FermatProofs.S_IsLocalRing_ringKrullDim_quotient_span_singleton_add_one_of_forall_minimalPrimes_notMem

open IsLocalRing RingTheory
open scoped Pointwise

namespace RegularLocalRingBasic

universe u v

namespace No4PatchingCore

section DimensionDrop

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

theorem annihilator_self_eq_bot (R : Type u) [CommRing R] : Module.annihilator R R = ⊥ := by
  rw [eq_bot_iff]
  intro r hr
  simpa using Module.mem_annihilator.mp hr 1

theorem ringKrullDim_quotSMulTop_succ_eq_of_forall_notMem_minimalPrimes
    {x : R} (hx : x ∈ maximalIdeal R) (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (QuotSMulTop x R) + 1 = ringKrullDim R := by
  rw [← Module.supportDim_quotient_eq_ringKrullDim, ← Module.supportDim_self_eq_ringKrullDim]
  refine Module.supportDim_quotSMulTop_succ_eq_of_notMem_minimalPrimes_of_mem_maximalIdeal
    ?_ hx
  intro p hp
  refine hxmin p ?_
  rwa [annihilator_self_eq_bot] at hp

theorem ringKrullDim_quotient_span_singleton_succ_eq_of_forall_notMem_minimalPrimes
    {x : R} (hx : x ∈ maximalIdeal R) (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by
  have hkey : ringKrullDim (QuotSMulTop x R) + 1 = ringKrullDim R :=
    ringKrullDim_quotSMulTop_succ_eq_of_forall_notMem_minimalPrimes hx hxmin
  have hspan : Ideal.span {x} = x • (⊤ : Ideal R) := by
    simp [← Submodule.ideal_span_singleton_smul]
  rw [ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquivAlgOfEq R hspan).toRingEquiv]
  exact hkey

end DimensionDrop

end No4PatchingCore

end RegularLocalRingBasic

open IsLocalRing

theorem solution
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {x : R}
    (hx : x ∈ maximalIdeal R) (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R :=
  RegularLocalRingBasic.No4PatchingCore.ringKrullDim_quotient_span_singleton_succ_eq_of_forall_notMem_minimalPrimes hx hxmin
end S_IsLocalRing_ringKrullDim_quotient_span_singleton_add_one_of_forall_minimalPrimes_notMem
end FermatProofs
end
section

open IsLocalRing
theorem IsLocalRing.ringKrullDim_quotient_span_singleton_add_one_of_forall_minimalPrimes_notMem
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {x : R}
    (hx : x ∈ maximalIdeal R) (hxmin : ∀ p ∈ minimalPrimes R, x ∉ p) :
    ringKrullDim (R ⧸ Ideal.span {x}) + 1 = ringKrullDim R := by p2m_exact_reverting @_root_.FermatProofs.S_IsLocalRing_ringKrullDim_quotient_span_singleton_add_one_of_forall_minimalPrimes_notMem.solution
end
section
namespace FermatProofs.S_Ideal_height_map_quotientMk_span_singleton_add_one

set_option autoImplicit false

universe u

open IsLocalRing

theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R] (p : Ideal R) [p.IsPrime] {x : R} (hx : x ∈ p)
    (hxmin : ∀ q ∈ minimalPrimes R, q ≤ p → x ∉ q) :
    (p.map (Ideal.Quotient.mk (Ideal.span {x}))).height + 1 = p.height := by
  classical
  set J : Ideal R := Ideal.span {x} with hJ
  set P : Ideal (R ⧸ J) := p.map (Ideal.Quotient.mk J) with hP
  have hJp : J ≤ p := by rw [hJ, Ideal.span_singleton_le_iff_mem]; exact hx
  have hker : RingHom.ker (Ideal.Quotient.mk J) ≤ p := by rw [Ideal.mk_ker]; exact hJp
  have hPprime : P.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hcomap : P.comap (Ideal.Quotient.mk J) = p := by
    rw [hP, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_eq_left.mpr hJp]
  have : P.LiesOver p := ⟨by rw [Ideal.under_def, Ideal.Quotient.algebraMap_eq, hcomap]⟩

  let Rp := Localization.AtPrime p
  have hxm : algebraMap R Rp x ∈ maximalIdeal Rp :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff Rp p x).mpr hx
  have hxmin' : ∀ Q ∈ minimalPrimes Rp, algebraMap R Rp x ∉ Q := by
    intro Q hQ hxQ
    have hQp : Q.IsPrime := hQ.1.1
    let q : Ideal R := Q.comap (algebraMap R Rp)
    have hqp : q ≤ p := by
      have : Q ≤ maximalIdeal Rp := IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top hQp)
      simpa [q, IsLocalization.AtPrime.under_maximalIdeal Rp p] using Ideal.comap_mono (f := algebraMap R Rp) this
    have hqmin : q ∈ minimalPrimes R := by
      rw [minimalPrimes_eq_minimals]
      refine ⟨Ideal.comap_isPrime _ Q, fun q' hq' hq'q => ?_⟩

      have : q'.IsPrime := hq'
      have hdisj : Disjoint (p.primeCompl : Set R) q' := by
        rw [Set.disjoint_left]
        intro r hr hr'
        exact hr (hqp (hq'q hr'))
      have hQ'p : (q'.map (algebraMap R Rp)).IsPrime :=
        IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl Rp q' hq' hdisj
      have hle : q'.map (algebraMap R Rp) ≤ Q := by
        calc q'.map (algebraMap R Rp) ≤ q.map (algebraMap R Rp) := Ideal.map_mono hq'q
          _ = Q := IsLocalization.map_under p.primeCompl Rp Q
      have hge : Q ≤ q'.map (algebraMap R Rp) := hQ.2 ⟨hQ'p, bot_le⟩ hle
      intro r hr
      have : algebraMap R Rp r ∈ q'.map (algebraMap R Rp) := hge hr
      have h' : r ∈ Ideal.under R (q'.map (algebraMap R Rp)) := this
      rwa [IsLocalization.under_map_of_isPrime_disjoint p.primeCompl Rp hq' hdisj] at h'
    exact hxmin q hqmin hqp hxQ

  have hdim := IsLocalRing.ringKrullDim_quotient_span_singleton_add_one_of_forall_minimalPrimes_notMem hxm hxmin'
  have h1 : ringKrullDim Rp = p.height := IsLocalization.AtPrime.ringKrullDim_eq_height p Rp

  have hmapJ : J.map (algebraMap R Rp) = Ideal.span {algebraMap R Rp x} := by
    rw [hJ, Ideal.map_span, Set.image_singleton]
  have hsub : Algebra.algebraMapSubmonoid (R ⧸ J) p.primeCompl = P.primeCompl :=
    Ideal.algebraMapSubmonoid_primeCompl_of_liesOver_surjective P p Ideal.Quotient.mk_surjective
  have : IsLocalization.AtPrime (Rp ⧸ J.map (algebraMap R Rp)) P := by
    rw [IsLocalization.AtPrime, ← hsub]
    infer_instance
  have h2 : ringKrullDim (Rp ⧸ J.map (algebraMap R Rp)) = P.height :=
    IsLocalization.AtPrime.ringKrullDim_eq_height P (Rp ⧸ J.map (algebraMap R Rp))
  rw [hmapJ] at h2
  rw [h2, h1] at hdim
  exact_mod_cast hdim
end S_Ideal_height_map_quotientMk_span_singleton_add_one
end FermatProofs
end
section

set_option autoImplicit false

universe u

theorem Ideal.height_map_quotientMk_span_singleton_add_one
    {R : Type u} [CommRing R] [IsNoetherianRing R] (p : Ideal R) [p.IsPrime] {x : R} (hx : x ∈ p)
    (hxmin : ∀ q ∈ minimalPrimes R, q ≤ p → x ∉ q) :
    (p.map (Ideal.Quotient.mk (Ideal.span {x}))).height + 1 = p.height := by p2m_exact_reverting @_root_.FermatProofs.S_Ideal_height_map_quotientMk_span_singleton_add_one.solution
end
