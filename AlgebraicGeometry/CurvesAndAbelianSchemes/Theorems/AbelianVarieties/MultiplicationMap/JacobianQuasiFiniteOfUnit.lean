import ForMathlib.Compatibility.Declarations
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiFinite.OfFormallyUnramified
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianUnramifiedSquareZeroCriterion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianUnramifiedOfUnit
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_one_of_sqZero_of_nsmul_eq_one_of_isUnit

set_option autoImplicit false
set_option maxHeartbeats 3200000

p2m_open "CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_one_of_sqZero_of_nsmul_eq_one_of_isUnit.GoodReductionJacobian"
open scoped TensorProduct

universe u

noncomputable section

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw"
p2m_open "GoodReductionJacobian"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "nsmul nsmul_zero nsmul_succ nsmul_natural idPoint schemeNsmul pointGroup one_natural mul_one one mul_natural mk inv one_mul mul"
p2m_open "GoodReductionJacobian.RelativeGroupLaw"

variable {R : Type u} [CommRing R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "one_coe_eq_comp_one"
theorem pow_eq_nsmul₂ (G : RelativeGroupLaw R f) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t f) :
    (letI := G.pointGroup t; x ^ n) = G.nsmul t n x :=
  _root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing.GoodReductionJacobian.RelativeGroupLaw.pow_eq_nsmul₂ G t n x

end RelativeGroupLaw
end GoodReductionJacobian

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw"
p2m_open "GoodReductionJacobian"

namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "nsmul nsmul_zero nsmul_succ nsmul_natural idPoint schemeNsmul pointGroup one_natural mul_one one mul_natural mk inv one_mul mul"
p2m_open "GoodReductionJacobian.RelativeGroupLaw"

variable {R : Type u} [CommRing R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "groupLawUnitSection"

p2m_export "GoodReductionJacobian.RelativeGroupLaw" "groupLawUnitSection_comp"

open CategoryTheory.Limits


end RelativeGroupLaw

end GoodReductionJacobian

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw"
p2m_open "GoodReductionJacobian"

namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "nsmul nsmul_zero nsmul_succ nsmul_natural idPoint schemeNsmul pointGroup one_natural mul_one one mul_natural mk inv one_mul mul"
p2m_open "GoodReductionJacobian.RelativeGroupLaw"

variable {R : Type u} [CommRing R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

end RelativeGroupLaw

end GoodReductionJacobian

section IsUnitDischarge

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw"
p2m_open "GoodReductionJacobian"

namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "nsmul nsmul_zero nsmul_succ nsmul_natural idPoint schemeNsmul pointGroup one_natural mul_one one mul_natural mk inv one_mul mul"
p2m_open "GoodReductionJacobian.RelativeGroupLaw"

variable {R : Type u} [Field R]
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing.GoodReductionJacobian.RelativeGroupLaw (SqZeroKerNTorsionFreeAt eq_of_kerRing_eq isReductionKerPoint_nsmul isReductionKerPoint_one kerAlg_apply kerAlg_nsmul_sub kerAlg_val_eq kerPointAlgHom)
theorem sqZeroKerNTorsionFreeAt_of_isUnit (G : RelativeGroupLaw R f)
    {n : ℕ} (hn : IsUnit (n : R)) :
    SqZeroKerNTorsionFreeAt G n := by
  intro R' S' φ hsurj hker t k hk hnk

  have huniq : ∀ p q : (Spec (CommRingCat.of R) : Scheme.{u}), p = q := fun p q =>
    (Subsingleton.elim (α := PrimeSpectrum R) p q :)
  let pt : (Spec (CommRingCat.of R) : Scheme.{u}) := (⊥ : PrimeSpectrum R)
  let j := A.affineCover.idx (G.groupLawUnitSection.base pt)
  let B₁ : CommRingCat.{u} := CommRingCat.of Γ(A.affineCover.X j, ⊤)
  have : IsAffine (A.affineCover.X j) := inferInstance
  let ι : Spec B₁ ⟶ A := (A.affineCover.X j).isoSpec.inv ≫ A.affineCover.f j
  have : IsOpenImmersion ι := inferInstance
  let : Algebra R B₁ := (Spec.preimage (ι ≫ f)).hom.toAlgebra
  have hιf : ι ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R B₁)) :=
    (Spec.map_preimage (ι ≫ f)).symm.trans (congrArg Spec.map (CommRingCat.hom_ext rfl))
  have hιe : Set.range G.groupLawUnitSection.base ⊆ Set.range ι.base := by
    rintro _ ⟨p, rfl⟩
    rw [huniq p pt]
    obtain ⟨q, hq⟩ := A.affineCover.covers (G.groupLawUnitSection.base pt)
    exact ⟨(A.affineCover.X j).isoSpec.hom.base q, by
      show (((A.affineCover.X j).isoSpec.hom ≫ (A.affineCover.X j).isoSpec.inv)
        ≫ A.affineCover.f j).base q = _
      rw [Iso.hom_inv_id, Category.id_comp]; exact hq⟩
  let : Algebra R R' := (Spec.preimage t).hom.toAlgebra
  have htR' : (algebraMap R R' : R →+* R') = (Spec.preimage t).hom := rfl

  have hδ := kerAlg_nsmul_sub G B₁ ι hιf hιe φ hsurj hker t htR' k hk n
  simp only [kerAlg_val_eq G B₁ ι hιf hιe φ hsurj hker t htR'
    (isReductionKerPoint_nsmul G φ t hk n) (isReductionKerPoint_one G φ t) hnk,
    sub_self, nsmul_eq_mul] at hδ
  have hun : IsUnit (n : R') := by
    have := hn.map (algebraMap R R'); rwa [map_natCast] at this
  have hkR0 : ∀ b, kerPointAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' k hk b
      = kerPointAlgHom G B₁ ι hιf hιe φ hsurj hker t htR' (G.one t)
          (isReductionKerPoint_one G φ t) b := fun b =>
    sub_eq_zero.mp (hun.mul_left_cancel ((hδ b).symm.trans (mul_zero _).symm))
  refine eq_of_kerRing_eq G B₁ ι hιe φ hsurj hker t hk
    (isReductionKerPoint_one G φ t) (CommRingCat.hom_ext (RingHom.ext fun b => ?_))
  rw [← kerAlg_apply G B₁ ι hιf hιe φ hsurj hker t htR',
    ← kerAlg_apply G B₁ ι hιf hιe φ hsurj hker t htR', hkR0]

end RelativeGroupLaw

end GoodReductionJacobian

end IsUnitDischarge

end

open CategoryTheory AlgebraicGeometry NeronModelInfra _root_.GoodReductionJacobian _root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_one_of_sqZero_of_nsmul_eq_one_of_isUnit.GoodReductionJacobian in
theorem _root_.GoodReductionJacobian.RelativeGroupLaw.eq_one_of_sqZero_of_nsmul_eq_one_of_isUnit
    {R : Type u} [Field R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    (G : RelativeGroupLaw R f) (n : ℕ) (hn : IsUnit (n : R))
    (R' S' : CommRingCat.{u}) (φ : R' ⟶ S') (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ.hom ^ 2 = ⊥)
    (t : Spec R' ⟶ Spec (CommRingCat.of R)) (k : SchemeHomOver t f)
    (hk : schemeHomOverComp (Spec.map φ) rfl k = G.one (Spec.map φ ≫ t))
    (hnk : G.nsmul t n k = G.one t) :
    k = G.one t :=
  GoodReductionJacobian.RelativeGroupLaw.sqZeroKerNTorsionFreeAt_of_isUnit G hn R' S' φ hφ hker t k hk hnk
end S_GoodReductionJacobian_RelativeGroupLaw_eq_one_of_sqZero_of_nsmul_eq_one_of_isUnit
end FermatProofs
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_locallyQuasiFinite_schemeNsmul_of_isUnit

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem _root_.GoodReductionJacobian.RelativeGroupLaw.locallyQuasiFinite_schemeNsmul_of_isUnit
    {R : Type u} [Field R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
    [LocallyOfFiniteType f] (G : RelativeGroupLaw R f)
    (hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
      G.mul t x y = G.mul t y x)
    (n : ℕ) (hn : IsUnit (n : R)) :
    LocallyQuasiFinite (G.schemeNsmul n) := by
  have : FormallyUnramified (G.schemeNsmul n) :=
    GoodReductionJacobian.RelativeGroupLaw.formallyUnramified_schemeNsmul_of_forall_sqZero G hcomm n
      (fun R' S' φ hφ hker t k hk hnk =>
        GoodReductionJacobian.RelativeGroupLaw.eq_one_of_sqZero_of_nsmul_eq_one_of_isUnit
          G n hn R' S' φ hφ hker t k hk hnk)
  have : LocallyOfFiniteType (G.schemeNsmul n) := by
    have h : LocallyOfFiniteType (G.schemeNsmul n ≫ f) := by
      rw [G.schemeNsmul_over]
      infer_instance
    exact AlgebraicGeometry.locallyOfFiniteType_of_comp (G.schemeNsmul n) f
  exact AlgebraicGeometry.LocallyQuasiFinite.of_formallyUnramified_of_locallyOfFiniteType _
end S_GoodReductionJacobian_RelativeGroupLaw_locallyQuasiFinite_schemeNsmul_of_isUnit
end FermatProofs
end
