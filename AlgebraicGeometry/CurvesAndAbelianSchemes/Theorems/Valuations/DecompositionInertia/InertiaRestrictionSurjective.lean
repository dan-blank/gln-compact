import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.FreyCurve.Ramification
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DecompositionInertia.DecompositionRestrictionSurjective
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.DecompositionInertia.DiscreteFrobeniusConjugationWildInertia
section
namespace FermatProofs.S_ValuationSubring_mem_inertiaSubgroup_map_subtype_iff

set_option autoImplicit false

open scoped Pointwise

namespace ValuationSubring
p2m_export "ValuationSubring" "comap subtype coe_mem_nonunits_iff mem_comap inertiaSubgroup ext nonunits mem_nonunits_iff mem_smul_pointwise_iff_exists decompositionSubgroup valuation_le_one_iff valuation"
namespace DecompositionRestriction
p2m_open "ValuationSubring"

open scoped Pointwise

variable {E F : Type*} [Field E] [Field F] [Algebra E F]

open FermatProofs.S_ValuationSubring_exists_isFrobeniusAt_pow_of_isDiscreteValuationRing.FrobeniusPowerDVR (mem_smul_iff)
theorem mem_decompositionSubgroup_iff (A : ValuationSubring F) (σ : F ≃ₐ[E] F) :
    σ ∈ A.decompositionSubgroup E ↔ ∀ x : F, σ x ∈ A ↔ x ∈ A := by
  rw [decompositionSubgroup, MulAction.mem_stabilizer_iff, SetLike.ext_iff]
  constructor
  · intro h x
    rw [← h (σ x), mem_smul_iff, AlgEquiv.symm_apply_apply]
  · intro h x
    rw [mem_smul_iff, ← h (σ.symm x), AlgEquiv.apply_symm_apply]

theorem _root_.ValuationSubring.mem_inertiaSubgroup_map_subtype_iff (A : ValuationSubring F) (σ : F ≃ₐ[E] F) :
    σ ∈ (A.inertiaSubgroup E).map (A.decompositionSubgroup E).subtype ↔
      (∀ x : F, σ x ∈ A ↔ x ∈ A) ∧ ∀ a : F, a ∈ A → σ a - a ∈ A.nonunits := by
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    have hD := (mem_decompositionSubgroup_iff A (δ : F ≃ₐ[E] F)).mp δ.2
    refine ⟨hD, fun a ha => ?_⟩
    have hker : MulSemiringAction.toRingAut (A.decompositionSubgroup E) (IsLocalRing.ResidueField A) δ = 1 :=
      (MonoidHom.mem_ker).mp hδ
    have h1 := RingEquiv.congr_fun hker (IsLocalRing.residue A ⟨a, ha⟩)
    simp only [MulSemiringAction.toRingAut_apply, MulSemiringAction.toRingEquiv_apply_apply,
      RingAut.one_apply] at h1
    rw [← IsLocalRing.ResidueField.residue_smul] at h1
    have h2 : (δ • (⟨a, ha⟩ : A)) - ⟨a, ha⟩ ∈ IsLocalRing.maximalIdeal A := Ideal.Quotient.eq.mp h1
    rw [← coe_mem_nonunits_iff] at h2
    simp at h2
    exact h2
  · rintro ⟨hD, hI⟩
    have hmem : σ ∈ A.decompositionSubgroup E := (mem_decompositionSubgroup_iff A σ).mpr hD
    refine ⟨⟨σ, hmem⟩, ?_, rfl⟩
    show (⟨σ, hmem⟩ : A.decompositionSubgroup E) ∈ A.inertiaSubgroup E
    rw [ValuationSubring.inertiaSubgroup, MonoidHom.mem_ker]
    ext r
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    rw [MulSemiringAction.toRingAut_apply, MulSemiringAction.toRingEquiv_apply_apply,
      ← IsLocalRing.ResidueField.residue_smul]
    change IsLocalRing.residue A _ = IsLocalRing.residue A a
    apply Ideal.Quotient.eq.mpr
    rw [← coe_mem_nonunits_iff]
    have h__af := hI a a.2
    simp at h__af ⊢
    exact h__af

end ValuationSubring.DecompositionRestriction

end S_ValuationSubring_mem_inertiaSubgroup_map_subtype_iff
end FermatProofs
end
section
namespace FermatProofs.S_ValuationSubring_exists_mem_decompositionSubgroup_forall_residue_smul_eq

set_option autoImplicit false

open scoped Pointwise

set_option maxHeartbeats 1600000

open scoped Pointwise

namespace DecompositionResidueAction

universe u v

end DecompositionResidueAction
p2m_reactivate "FermatProofs.S_ValuationSubring_exists_mem_decompositionSubgroup_forall_residue_smul_eq.DecompositionResidueAction"

namespace DecompositionResidueAction

section Rao

open Polynomial
open scoped IntermediateField

set_option synthInstance.maxHeartbeats 800000

universe u' v'
variable {M : Type u'} {L : Type v'} [Field M] [Field L] [Algebra M L]
variable {A₀ : ValuationSubring M}

open FermatProofs.S_ValuationSubring_exists_mem_decompositionSubgroup_restrictNormal_eq.DecompositionRestrictionLift (LiesOverVal aeval_truncQ_succ baseRing exists_poly_unit_coeff intCl isIntegral_aeval_truncQ truncQ)
theorem exists_intCl_mul_eq [Algebra.IsAlgebraic M L] {V : ValuationSubring L} (h : LiesOverVal V A₀)
    (x : L) (hx : x ∈ V) :
    ∃ b s : L, b ∈ intCl (L := L) A₀ ∧ s ∈ intCl (L := L) A₀ ∧ V.valuation s = 1 ∧ x * s = b := by
  obtain ⟨p, hp, j, hj⟩ := exists_poly_unit_coeff (L := L) A₀ x
  set u : ℕ → L := fun k => aeval x (truncQ p k) with hu
  have hint : ∀ k, u k ∈ intCl (L := L) A₀ := fun k => isIntegral_aeval_truncQ p x hp k
  have hrel : ∀ k, x * u (k + 1) + algebraMap (baseRing (L := L) A₀) L (p.coeff k) = u k :=
    fun k => aeval_truncQ_succ p x k
  have huV : ∀ k, V.valuation (u k) ≤ 1 := fun k => (V.valuation_le_one_iff _).mpr (h.intCl_le (hint k))
  have hxV : V.valuation x ≤ 1 := (V.valuation_le_one_iff _).mpr hx
  have hcoef1 : algebraMap (baseRing (L := L) A₀) L (p.coeff j) = 1 := by rw [hj, map_one]
  have hrelj : x * u (j + 1) + 1 = u j := by rw [← hcoef1]; exact hrel j
  by_cases hunit : V.valuation (u (j + 1)) = 1
  · refine ⟨u j - 1, u (j + 1), ?_, hint (j + 1), hunit, ?_⟩
    · exact Subalgebra.sub_mem _ (hint j) (Subalgebra.one_mem _)
    · rw [← hrelj, add_sub_cancel_right]
  · have hlt : V.valuation (u (j + 1)) < 1 := lt_of_le_of_ne (huV (j + 1)) hunit
    have hsmall : V.valuation (x * u (j + 1)) < 1 := by
      rw [map_mul]
      calc V.valuation x * V.valuation (u (j + 1)) ≤ 1 * V.valuation (u (j + 1)) := by gcongr
        _ < 1 := by rwa [one_mul]
    have huj : V.valuation (u j) = 1 := by
      rw [← hrelj, add_comm, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
    cases j with
    | zero =>
      exfalso
      have h0 : u 0 = 0 := hp
      rw [h0, map_zero] at huj
      exact zero_ne_one huj
    | succ k =>
      refine ⟨u k - algebraMap (baseRing (L := L) A₀) L (p.coeff k), u (k + 1), ?_, hint (k + 1), huj, ?_⟩
      · exact Subalgebra.sub_mem _ (hint k) (Subalgebra.algebraMap_mem _ _)
      · rw [← hrel k, add_sub_cancel_right]

noncomputable def resMap {V : ValuationSubring L} (h : LiesOverVal V A₀) :
    intCl (L := L) A₀ →+* IsLocalRing.ResidueField V :=
  (IsLocalRing.residue V).comp
    { toFun := fun r => ⟨(r : L), h.intCl_le r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

theorem resMap_apply {V : ValuationSubring L} (h : LiesOverVal V A₀) (r : intCl (L := L) A₀) :
    resMap h r = IsLocalRing.residue V ⟨(r : L), h.intCl_le r.2⟩ := rfl

open FermatProofs.S_ValuationSubring_exists_mem_decompositionSubgroup_restrictNormal_eq.DecompositionRestrictionLift (center)
theorem resMap_eq_zero_iff {V : ValuationSubring L} (h : LiesOverVal V A₀) (r : intCl (L := L) A₀) :
    resMap h r = 0 ↔ r ∈ center h := by
  rw [resMap_apply, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  rfl

theorem ker_resMap {V : ValuationSubring L} (h : LiesOverVal V A₀) : RingHom.ker (resMap h) = center h := by
  ext r
  rw [RingHom.mem_ker, resMap_eq_zero_iff]

attribute [local instance] FermatProofs.S_ValuationSubring_exists_mem_decompositionSubgroup_restrictNormal_eq.DecompositionRestrictionLift.center_isPrime
open FermatProofs.S_ValuationSubring_exists_mem_decompositionSubgroup_restrictNormal_eq.DecompositionRestrictionLift (center_isPrime)
theorem center_isMaximal {V : ValuationSubring L} (h : LiesOverVal V A₀) : (center h).IsMaximal := by

  have hmax : ((center h).comap (algebraMap (baseRing (L := L) A₀) (intCl (L := L) A₀))).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    constructor
    · rw [Ideal.mem_comap, map_one]
      exact (Ideal.ne_top_iff_one _).mp (center_isPrime h).ne_top
    · intro J c hJ hc hcJ

      have hc1 : V.valuation ((c : L)) = 1 := by
        have hle := h.valuation_le_one_of_mem_baseRing c.2
        have hnot : ¬ V.valuation (algebraMap (baseRing (L := L) A₀) (intCl (L := L) A₀) c : L) < 1 := hc
        exact le_antisymm hle (not_lt.mp hnot)
      obtain ⟨m, hm, hmc⟩ := c.2
      have hc0 : (c : L) ≠ 0 := fun h0 => by rw [h0, map_zero] at hc1; exact zero_ne_one hc1
      have hm0 : m ≠ 0 := fun h0 => hc0 (by rw [← hmc, h0, map_zero])
      have hminv : m⁻¹ ∈ A₀ := by
        rw [← h.mem_iff, map_inv₀, hmc, ← V.valuation_le_one_iff, map_inv₀, hc1, inv_one]
      have hcinv : (c : L)⁻¹ ∈ baseRing (L := L) A₀ := ⟨m⁻¹, hminv, by rw [map_inv₀, hmc]⟩
      have hunit : IsUnit c := by
        refine isUnit_iff_exists_inv.mpr ⟨⟨(c : L)⁻¹, hcinv⟩, Subtype.ext (mul_inv_cancel₀ hc0)⟩
      exact J.eq_top_of_isUnit_mem hcJ hunit ▸ Submodule.mem_top
  have : Algebra.IsIntegral (baseRing (L := L) A₀) (intCl (L := L) A₀) := inferInstance
  have := center_isPrime h
  exact CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := baseRing (L := L) A₀) (center h) hmax

theorem resMap_surjective [Algebra.IsAlgebraic M L] {V : ValuationSubring L} (h : LiesOverVal V A₀) :
    Function.Surjective (resMap h) := by
  intro y
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨b, s, hb, hs, hs1, hab⟩ := exists_intCl_mul_eq h (a : L) a.2
  have hs0 : s ≠ 0 := fun h0 => by rw [h0, map_zero] at hs1; exact zero_ne_one hs1

  have hsres : resMap h ⟨s, hs⟩ ≠ 0 := by
    rw [Ne, resMap_eq_zero_iff]
    change ¬ V.valuation s < 1
    rw [hs1]; exact lt_irrefl 1

  have := center_isMaximal h
  let θbar : (intCl (L := L) A₀ ⧸ center h) →+* IsLocalRing.ResidueField V :=
    Ideal.Quotient.lift (center h) (resMap h) (fun r hr => (resMap_eq_zero_iff h r).mpr hr)
  let : Field (intCl (L := L) A₀ ⧸ center h) := Ideal.Quotient.field (center h)
  have hinv : (resMap h ⟨s, hs⟩)⁻¹ ∈ θbar.fieldRange := by
    apply Subfield.inv_mem
    exact ⟨Ideal.Quotient.mk _ ⟨s, hs⟩, by simp [θbar]⟩
  obtain ⟨q, hq⟩ := hinv
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hr : resMap h r = (resMap h ⟨s, hs⟩)⁻¹ := by simpa [θbar] using hq
  refine ⟨⟨b, hb⟩ * r, ?_⟩
  rw [map_mul, hr]

  have hmul : IsLocalRing.residue V a * resMap h ⟨s, hs⟩ = resMap h ⟨b, hb⟩ := by
    rw [resMap_apply, resMap_apply, ← map_mul]
    congr 1
    exact Subtype.ext hab
  rw [← hmul, mul_assoc, mul_inv_cancel₀ hsres, mul_one]

theorem exists_algebraMap_eq_of_fixed [IsGalois M L] (x : L) (hx : ∀ g : L ≃ₐ[M] L, g x = x) :
    ∃ m : M, algebraMap M L m = x := by
  have h := InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField M L)
  rw [IntermediateField.fixingSubgroup_bot] at h
  have : x ∈ (⊥ : IntermediateField M L) := by
    rw [← h, IntermediateField.mem_fixedField_iff]
    exact fun g _ => hx g
  rwa [IntermediateField.mem_bot] at this

attribute [local instance] FermatProofs.S_ValuationSubring_exists_mem_decompositionSubgroup_restrictNormal_eq.DecompositionRestrictionLift.fixedAlgebra
attribute [local instance] FermatProofs.S_ValuationSubring_exists_mem_decompositionSubgroup_restrictNormal_eq.DecompositionRestrictionLift.fixedIsInvariant
attribute [local instance] FermatProofs.S_ValuationSubring_exists_mem_decompositionSubgroup_restrictNormal_eq.DecompositionRestrictionLift.fixedSMulCommClass
attribute [local instance] FermatProofs.S_ValuationSubring_exists_mem_decompositionSubgroup_restrictNormal_eq.DecompositionRestrictionLift.galAction
open FermatProofs.S_ValuationSubring_exists_mem_decompositionSubgroup_restrictNormal_eq.DecompositionRestrictionLift (continuousSMul_gal eq_of_center_eq fixedAlgebra_algebraMap fixedSubring mem_center_iff mem_nonunits_smul_iff smul_mem_intCl)
theorem exists_stabilizer_residue_eq [IsGalois M L] {V : ValuationSubring L} (h : LiesOverVal V A₀)
    (φ : IsLocalRing.ResidueField V ≃+* IsLocalRing.ResidueField V)
    (hφ : ∀ (m : M) (hm : algebraMap M L m ∈ V), φ (IsLocalRing.residue V ⟨algebraMap M L m, hm⟩) =
      IsLocalRing.residue V ⟨algebraMap M L m, hm⟩) :
    ∃ g : L ≃ₐ[M] L, g • V = V ∧
      ∀ (a : L) (ha : a ∈ V) (hga : g a ∈ V), IsLocalRing.residue V ⟨g a, hga⟩ = φ (IsLocalRing.residue V ⟨a, ha⟩) := by
  classical
  let : TopologicalSpace (intCl (L := L) A₀) := ⊥
  have : DiscreteTopology (intCl (L := L) A₀) := ⟨rfl⟩
  have : ContinuousSMul (L ≃ₐ[M] L) (intCl (L := L) A₀) := continuousSMul_gal A₀
  have := center_isPrime h
  have := center_isMaximal h

  have hsurjθ := resMap_surjective h
  let e : (intCl (L := L) A₀ ⧸ center h) ≃+* IsLocalRing.ResidueField V :=
    (Ideal.quotEquivOfEq (ker_resMap h).symm).trans (RingHom.quotientKerEquivOfSurjective hsurjθ)
  have he : ∀ r : intCl (L := L) A₀, e (Ideal.Quotient.mk (center h) r) = resMap h r := fun r => rfl

  let ψ₀ : (intCl (L := L) A₀ ⧸ center h) ≃+* (intCl (L := L) A₀ ⧸ center h) := e.trans (φ.trans e.symm)
  have hψ₀ : ∀ r : intCl (L := L) A₀, e (ψ₀ (Ideal.Quotient.mk (center h) r)) = φ (resMap h r) := by
    intro r
    show e (e.symm (φ (e (Ideal.Quotient.mk (center h) r)))) = _
    rw [RingEquiv.apply_symm_apply, he]

  have hψ₀fix : ∀ c : fixedSubring (L := L) A₀,
      ψ₀ (Ideal.Quotient.mk (center h) (c : intCl (L := L) A₀)) = Ideal.Quotient.mk (center h) (c : intCl (L := L) A₀) := by
    intro c
    apply e.injective
    rw [hψ₀, he, resMap_apply]
    obtain ⟨m, hm⟩ := exists_algebraMap_eq_of_fixed ((c : intCl (L := L) A₀) : L)
      (fun g => congrArg Subtype.val (c.2 g))
    have hmV : algebraMap M L m ∈ V := by rw [hm]; exact h.intCl_le (c : intCl (L := L) A₀).2
    have : (⟨((c : intCl (L := L) A₀) : L), h.intCl_le (c : intCl (L := L) A₀).2⟩ : V) = ⟨algebraMap M L m, hmV⟩ :=
      Subtype.ext hm.symm
    rw [this, hφ m hmV]
  let ψ : (intCl (L := L) A₀ ⧸ center h) ≃ₐ[fixedSubring (L := L) A₀ ⧸ (center h).under (fixedSubring (L := L) A₀)]
      (intCl (L := L) A₀ ⧸ center h) :=
    AlgEquiv.ofRingEquiv (f := ψ₀) (by
      intro c
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [Ideal.Quotient.algebraMap_mk_of_liesOver, fixedAlgebra_algebraMap]
      exact hψ₀fix c)

  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := L ≃ₐ[M] L)
    ((center h).under (fixedSubring (L := L) A₀)) (center h) ψ

  have hgr : ∀ r : intCl (L := L) A₀, resMap h ((g : L ≃ₐ[M] L) • r) = φ (resMap h r) := by
    intro r
    have h1 := AlgEquiv.congr_fun hg (Ideal.Quotient.mk (center h) r)
    rw [Ideal.Quotient.stabilizerHom_apply] at h1

    have h2 : e (Ideal.Quotient.mk (center h) ((g : L ≃ₐ[M] L) • r)) = e (ψ₀ (Ideal.Quotient.mk (center h) r)) := by
      rw [show ((g : L ≃ₐ[M] L) • r) = g • r from rfl, h1]; rfl
    rwa [he, hψ₀] at h2

  have hgQ : (g : L ≃ₐ[M] L) • center h = center h := g.2
  have hgV : (g : L ≃ₐ[M] L) • V = V := by
    refine eq_of_center_eq (h.smul (g : L ≃ₐ[M] L)) h fun r hr => ?_
    rw [mem_nonunits_smul_iff]
    have e1 : (g : L ≃ₐ[M] L)⁻¹ r ∈ V.nonunits ↔ (g : L ≃ₐ[M] L)⁻¹ • (⟨r, hr⟩ : intCl (L := L) A₀) ∈ center h :=
      (mem_center_iff h ((g : L ≃ₐ[M] L)⁻¹ • (⟨r, hr⟩ : intCl (L := L) A₀))).symm
    have e2 : r ∈ V.nonunits ↔ (⟨r, hr⟩ : intCl (L := L) A₀) ∈ center h := (mem_center_iff h ⟨r, hr⟩).symm
    rw [e1, e2, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, hgQ]
  refine ⟨(g : L ≃ₐ[M] L), hgV, fun a ha hga => ?_⟩

  obtain ⟨b, s, hb, hs, hs1, hab⟩ := exists_intCl_mul_eq h a ha
  have hs0 : s ≠ 0 := fun h0 => by rw [h0, map_zero] at hs1; exact zero_ne_one hs1
  have hsV : s ∈ V := h.intCl_le hs
  have hbV : b ∈ V := h.intCl_le hb
  have hgsV : (g : L ≃ₐ[M] L) s ∈ V := h.intCl_le (smul_mem_intCl A₀ hs _)
  have hgbV : (g : L ≃ₐ[M] L) b ∈ V := h.intCl_le (smul_mem_intCl A₀ hb _)
  have hsres : IsLocalRing.residue V ⟨s, hsV⟩ ≠ 0 := by
    rw [Ne, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    change ¬ V.valuation s < 1
    rw [hs1]; exact lt_irrefl 1

  have e1 : IsLocalRing.residue V ⟨(g : L ≃ₐ[M] L) s, hgsV⟩ = φ (IsLocalRing.residue V ⟨s, hsV⟩) := hgr ⟨s, hs⟩
  have e2 : IsLocalRing.residue V ⟨(g : L ≃ₐ[M] L) b, hgbV⟩ = φ (IsLocalRing.residue V ⟨b, hbV⟩) := hgr ⟨b, hb⟩
  have e3 : IsLocalRing.residue V ⟨a, ha⟩ * IsLocalRing.residue V ⟨s, hsV⟩ = IsLocalRing.residue V ⟨b, hbV⟩ := by
    rw [← map_mul]; congr 1; exact Subtype.ext hab
  have e4 : IsLocalRing.residue V ⟨(g : L ≃ₐ[M] L) a, hga⟩ * IsLocalRing.residue V ⟨(g : L ≃ₐ[M] L) s, hgsV⟩ =
      IsLocalRing.residue V ⟨(g : L ≃ₐ[M] L) b, hgbV⟩ := by
    rw [← map_mul]; congr 1; apply Subtype.ext
    show (g : L ≃ₐ[M] L) a * (g : L ≃ₐ[M] L) s = (g : L ≃ₐ[M] L) b
    rw [← map_mul, hab]
  have hφs0 : φ (IsLocalRing.residue V ⟨s, hsV⟩) ≠ 0 := by
    rw [Ne, map_eq_zero_iff φ φ.injective]; exact hsres
  apply mul_right_cancel₀ hφs0
  rw [← e1, e4, e2, ← e3, map_mul, e1]

end Rao
p2m_reactivate "FermatProofs.S_ValuationSubring_exists_mem_decompositionSubgroup_forall_residue_smul_eq.DecompositionResidueAction"

end DecompositionResidueAction
p2m_reactivate "FermatProofs.S_ValuationSubring_exists_mem_decompositionSubgroup_forall_residue_smul_eq.DecompositionResidueAction"

open FermatProofs.S_ValuationSubring_exists_mem_decompositionSubgroup_restrictNormal_eq.DecompositionRestrictionLift (LiesOverVal)
open DecompositionResidueAction in

theorem _root_.ValuationSubring.exists_mem_decompositionSubgroup_forall_residue_smul_eq
    {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (A : ValuationSubring L)
    (φ : IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField A)
    (hφ : ∀ (x : K) (hx : algebraMap K L x ∈ A),
      φ (IsLocalRing.residue A ⟨algebraMap K L x, hx⟩) = IsLocalRing.residue A ⟨algebraMap K L x, hx⟩) :
    ∃ σ : L ≃ₐ[K] L, ∃ hσ : σ ∈ A.decompositionSubgroup K,
      ∀ a : A, IsLocalRing.residue A ((⟨σ, hσ⟩ : A.decompositionSubgroup K) • a) = φ (IsLocalRing.residue A a) := by
  have h : LiesOverVal A (A.comap (algebraMap K L)) := rfl
  obtain ⟨g, hgA, hres⟩ := exists_stabilizer_residue_eq h φ hφ
  refine ⟨g, hgA, fun a => ?_⟩
  have hga : g (a : L) ∈ A := by
    have : g • (a : L) ∈ g • A := ValuationSubring.smul_mem_pointwise_smul g _ A a.2
    rw [hgA] at this
    exact this
  have := hres (a : L) a.2 hga
  convert this using 2
end S_ValuationSubring_exists_mem_decompositionSubgroup_forall_residue_smul_eq
end FermatProofs
end
section
namespace FermatProofs.S_ValuationSubring_exists_mem_inertiaSubgroupIn_restrictNormal_eq

set_option autoImplicit false

open scoped Pointwise

namespace InertiaRestrictionLift

variable {K L : Type} [Field K] [Field L] [Algebra K L]

open FermatProofs.S_ValuationSubring_exists_mem_decompositionSubgroup_restrictNormal_eq.DecompositionRestrictionLift (mem_nonunits_iff_eq_zero_or_inv_not_mem)
theorem mem_nonunits_comap_iff (A : ValuationSubring L) (M : IntermediateField K L) (z : M) :
    z ∈ (A.comap (algebraMap M L)).nonunits ↔ algebraMap M L z ∈ A.nonunits := by
  rw [mem_nonunits_iff_eq_zero_or_inv_not_mem, mem_nonunits_iff_eq_zero_or_inv_not_mem, map_eq_zero_iff _ (algebraMap M L).injective,
    ValuationSubring.mem_comap, map_inv₀]

end InertiaRestrictionLift

open InertiaRestrictionLift in

theorem _root_.ValuationSubring.exists_mem_inertiaSubgroupIn_restrictNormal_eq
    {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    (M : IntermediateField K L) [Normal K M]
    (A : ValuationSubring L) (τ : M ≃ₐ[K] M)
    (hτ : τ ∈ (A.comap (algebraMap M L)).inertiaSubgroupIn K) :
    ∃ σ : L ≃ₐ[K] L, σ ∈ A.inertiaSubgroupIn K ∧ σ.restrictNormal M = τ := by

  obtain ⟨hτB, hτres⟩ := (ValuationSubring.mem_inertiaSubgroup_map_subtype_iff (A.comap (algebraMap M L)) τ).mp hτ
  have hτB' : τ • (A.comap (algebraMap M L)) = A.comap (algebraMap M L) := by
    ext y
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, AlgEquiv.smul_def]
    constructor
    · intro h
      have := (hτB (τ⁻¹ y)).mpr h
      rwa [show τ (τ⁻¹ y) = y from by change (τ * τ⁻¹) y = y; rw [mul_inv_cancel]; rfl] at this
    · intro h
      apply (hτB (τ⁻¹ y)).mp
      rwa [show τ (τ⁻¹ y) = y from by change (τ * τ⁻¹) y = y; rw [mul_inv_cancel]; rfl]

  obtain ⟨σ₀, hσ₀D, hσ₀τ⟩ := ValuationSubring.exists_mem_decompositionSubgroup_restrictNormal_eq M A τ hτB'
  have hres₀ : ∀ m : M, σ₀ (algebraMap M L m) = algebraMap M L (τ m) := fun m => by
    rw [← hσ₀τ, AlgEquiv.restrictNormal_commutes]
  have hσ₀A : ∀ x : L, σ₀ x ∈ A ↔ x ∈ A := by
    intro x
    have h1 : x ∈ σ₀⁻¹ • A ↔ σ₀ x ∈ A := by
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, AlgEquiv.smul_def]
    rw [← h1]
    have : σ₀⁻¹ • A = A := by
      have h := hσ₀D
      rw [ValuationSubring.decompositionSubgroup, MulAction.mem_stabilizer_iff] at h
      rw [inv_smul_eq_iff]; exact h.symm
    rw [this]

  let d₀ : A.decompositionSubgroup K := ⟨σ₀, hσ₀D⟩
  let φ : IsLocalRing.ResidueField A ≃+* IsLocalRing.ResidueField A :=
    MulSemiringAction.toRingAut (A.decompositionSubgroup K) (IsLocalRing.ResidueField A) d₀
  have hφ : ∀ a : A, φ (IsLocalRing.residue A a) = IsLocalRing.residue A (d₀ • a) := by
    intro a
    show d₀ • IsLocalRing.residue A a = _
    rw [IsLocalRing.ResidueField.residue_smul]
  have hd₀a : ∀ a : A, ((d₀ • a : A) : L) = σ₀ (a : L) := fun a => rfl

  have : IsGalois M L := IsGalois.tower_top_of_isGalois K M L
  have hφM : ∀ (m : M) (hm : algebraMap M L m ∈ A),
      φ (IsLocalRing.residue A ⟨algebraMap M L m, hm⟩) = IsLocalRing.residue A ⟨algebraMap M L m, hm⟩ := by
    intro m hm
    have hmB : m ∈ A.comap (algebraMap M L) := hm
    have hmove := hτres m hmB
    rw [mem_nonunits_comap_iff, map_sub, ← hres₀] at hmove

    have hσm : σ₀ (algebraMap M L m) ∈ A := (hσ₀A _).mpr hm
    have hsubmax : (⟨σ₀ (algebraMap M L m), hσm⟩ - ⟨algebraMap M L m, hm⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
      rw [← ValuationSubring.coe_mem_nonunits_iff]
      exact hmove
    rw [hφ, eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    have : (d₀ • (⟨algebraMap M L m, hm⟩ : A)) = ⟨σ₀ (algebraMap M L m), hσm⟩ := Subtype.ext rfl
    rw [this]

    have := Ideal.neg_mem_iff (IsLocalRing.maximalIdeal A) |>.mpr hsubmax
    rwa [neg_sub] at this

  obtain ⟨g, hgD, hg⟩ := ValuationSubring.exists_mem_decompositionSubgroup_forall_residue_smul_eq (K := M) A φ hφM
  have hgA : ∀ x : L, g x ∈ A ↔ x ∈ A := by
    intro x
    have h1 : x ∈ g⁻¹ • A ↔ g x ∈ A := by
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, AlgEquiv.smul_def]
    rw [← h1]
    have : g⁻¹ • A = A := by
      have h := hgD
      rw [ValuationSubring.decompositionSubgroup, MulAction.mem_stabilizer_iff] at h
      rw [inv_smul_eq_iff]; exact h.symm
    rw [this]

  let g' : L ≃ₐ[K] L := g.restrictScalars K
  have hg'apply : ∀ x, g' x = g x := fun _ => rfl
  refine ⟨σ₀ * g'⁻¹, ?_, ?_⟩
  ·
    rw [ValuationSubring.inertiaSubgroupIn, ValuationSubring.mem_inertiaSubgroup_map_subtype_iff]
    have hg'inv : ∀ x, g'⁻¹ x = g⁻¹ x := fun _ => rfl
    constructor
    · intro x
      rw [AlgEquiv.mul_apply, hσ₀A, hg'inv]
      have := hgA (g⁻¹ x)
      rw [show g (g⁻¹ x) = x from by change (g * g⁻¹) x = x; rw [mul_inv_cancel]; rfl] at this
      exact this.symm
    · intro a ha
      rw [AlgEquiv.mul_apply, hg'inv]
      set b := g⁻¹ a with hb
      have hbA : b ∈ A := by
        rw [← hgA, hb, show g (g⁻¹ a) = a from by change (g * g⁻¹) a = a; rw [mul_inv_cancel]; rfl]
        exact ha
      have hab : a = g b := by rw [hb]; change a = (g * g⁻¹) a; rw [mul_inv_cancel]; rfl
      have hσbA : σ₀ b ∈ A := (hσ₀A b).mpr hbA

      have e1 : IsLocalRing.residue A ⟨σ₀ b, hσbA⟩ = φ (IsLocalRing.residue A ⟨b, hbA⟩) := by
        rw [hφ]; rfl
      have e2 : IsLocalRing.residue A ⟨a, ha⟩ = φ (IsLocalRing.residue A ⟨b, hbA⟩) := by
        rw [← hg ⟨b, hbA⟩]
        congr 1
        exact Subtype.ext hab
      have hcoe : ((⟨σ₀ b, hσbA⟩ - ⟨a, ha⟩ : A) : L) = σ₀ b - a := rfl
      rw [← hcoe, ValuationSubring.coe_mem_nonunits_iff, ← IsLocalRing.residue_eq_zero_iff, map_sub, e1, e2, sub_self]
  ·
    apply AlgEquiv.ext
    intro m
    apply (algebraMap M L).injective
    rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.mul_apply, ← hres₀]
    congr 1
    show g⁻¹ (algebraMap M L m) = algebraMap M L m
    exact (g⁻¹).commutes m
end S_ValuationSubring_exists_mem_inertiaSubgroupIn_restrictNormal_eq
end FermatProofs
end
