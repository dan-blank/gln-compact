import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.SpreadingOutClosedImmersion
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.FinitelyGenerated.MaximalIdealFiniteQuotient
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Automorphisms.JacobianDescentOfPolarizedAutomorphism
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Automorphisms.JacobianPolarizedAutomorphismFiniteOrder
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianIdentityOfQuotientFibre
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_schemeHomOverNpow_eq_schemeHomOverId_of_isIso_of_pullback_pol_iso_of_isAlgClosed


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.PolarisedAbelianScheme

namespace AutFinT

section Npow
variable {B X : Scheme.{0}} {f : X ⟶ B}

theorem npow_comp_eq {X' B' : Scheme.{0}} {f' : X' ⟶ B'} (gA : X' ⟶ X)
    (β : SchemeHomOver f f) (β' : SchemeHomOver f' f') (h : β'.1 ≫ gA = gA ≫ β.1) (i : ℕ) :
    (schemeHomOverNpow β' i).1 ≫ gA = gA ≫ (schemeHomOverNpow β i).1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    simp only [schemeHomOverNpow_succ, NeronModelInfra.schemeHomOverComp_coe, Category.assoc, h]
    rw [← Category.assoc, ih, Category.assoc]

end Npow

section Hom
variable {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)} (L : RelativeGroupLaw R f)

def IsHom (σ : SchemeHomOver f f) : Prop :=
  ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
    NeronModelInfra.schemeHomOverComp (L.mul t x y) σ =
      L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ)

theorem IsHom.id : IsHom L (schemeHomOverId f) := by
  intro T t x y; simp

theorem IsHom.comp {σ τ : SchemeHomOver f f} (hσ : IsHom L σ) (hτ : IsHom L τ) :
    IsHom L (NeronModelInfra.schemeHomOverComp σ τ) := by
  intro T t x y
  rw [← schemeHomOverComp_assoc, hσ, hτ, schemeHomOverComp_assoc, schemeHomOverComp_assoc]

theorem IsHom.npow {σ : SchemeHomOver f f} (hσ : IsHom L σ) (i : ℕ) : IsHom L (schemeHomOverNpow σ i) := by
  induction i with
  | zero => exact IsHom.id L
  | succ i ih => rw [schemeHomOverNpow_succ]; exact ih.comp L hσ

end Hom

theorem main
    {g d n : ℕ} {k : Type} [Field k] [IsAlgClosed k] (u : PolarisedAbelianScheme g d n k)
    (σ : SchemeHomOver u.f u.f) (hσiso : IsIso σ.1)
    (hσ : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t u.f),
      NeronModelInfra.schemeHomOverComp (u.L.mul t x y) σ =
        u.L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ))
    (polarization_condition : ∀ s : ↥(Spec (CommRingCat.of k)), ∃ U : (Spec (CommRingCat.of k)).Opens, s ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (u.f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback σ.1).obj u.pol) ≅
        (Scheme.Modules.pullback (u.f ⁻¹ᵁ U).ι).obj u.pol)) :
    ∃ m : ℕ, m ≠ 0 ∧ NeronModelInfra.schemeHomOverNpow σ m = NeronModelInfra.schemeHomOverId u.f := by

  have hA := AlgebraicGeometry.PolarisedAbelianScheme.exists_fg_subalgebra_abelianScheme_closedImmersionBySections_comp_eq_comp_of_isIso_of_pullback_pol_iso
    u σ hσiso hσ polarization_condition
  obtain ⟨R, hRfg, A₀, f₀, L₀, hA₀, M₀, hM₀, hci₀, σ₀, hσ₀iso, hσ₀, hpol₀, gA, hg, hgmul, hgpol, hcomm⟩ := hA
  have hft : Algebra.FiniteType ℤ ↥R := ⟨(Subalgebra.fg_top R).mpr hRfg⟩
  have : IsNoetherianRing ↥R := Algebra.FiniteType.isNoetherianRing ℤ ↥R

  have hB := Algebra.FiniteType.exists_isMaximal_and_finite_quotient_of_int ↥R
  obtain ⟨𝔪, h𝔪, hfin⟩ := hB
  have := h𝔪
  let : Field (↥R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have : Finite (↥R ⧸ 𝔪) := hfin

  have hC := GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isPullback_closedImmersionBySections_comp_eq_comp_of_isIso_of_pullback_iso
    (Ideal.Quotient.mk 𝔪) hA₀ L₀ M₀ hM₀ hci₀ σ₀ hσ₀iso hσ₀ hpol₀
  obtain ⟨A₁, f₁, L₁, hA₁, M₁, hM₁, hci₁, σ₁, hσ₁iso, hσ₁, hpol₁, p, hp, hpmul, hpM, hpcomm⟩ := hC

  have hE := GoodReductionJacobian.AbelianSchemePropertyBundle.exists_schemeHomOverNpow_eq_schemeHomOverId_of_isIso_of_pullback_iso_of_finite
    hA₁ M₁ hM₁ hci₁ σ₁ hσ₁iso hpol₁
  obtain ⟨m, hm, hord₁⟩ := hE

  have hσ₀' : IsHom L₀ σ₀ := hσ₀
  have hordR : schemeHomOverNpow σ₀ m = schemeHomOverId f₀ := by
    refine GoodReductionJacobian.AbelianSchemePropertyBundle.eq_schemeHomOverId_of_forall_schemeHomOverComp_eq_quotient_of_isDomain
      hA₀ L₀ (schemeHomOverNpow σ₀ m) (hσ₀'.npow L₀ m) 𝔪 ?_
    intro K _ _ κ x
    apply Subtype.ext
    rw [NeronModelInfra.schemeHomOverComp_coe]
    have wx : x.1 ≫ f₀ = Spec.map (CommRingCat.ofHom κ) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk 𝔪)) := by
      rw [x.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hx : hp.lift x.1 (Spec.map (CommRingCat.ofHom κ)) wx ≫ p = x.1 := hp.lift_fst _ _ _
    rw [← hx, Category.assoc, ← npow_comp_eq p σ₀ σ₁ hpcomm m, hord₁, schemeHomOverId_coe, Category.id_comp]

  refine ⟨m, hm, ?_⟩
  apply Subtype.ext
  rw [schemeHomOverId_coe]
  apply hg.hom_ext
  · rw [npow_comp_eq gA σ₀ σ hcomm m, hordR, schemeHomOverId_coe, Category.comp_id, Category.id_comp]
  · rw [(schemeHomOverNpow σ m).2, Category.id_comp]

end AutFinT

theorem solution
    {g d n : ℕ} {k : Type} [Field k] [IsAlgClosed k] (u : PolarisedAbelianScheme g d n k)
    (σ : SchemeHomOver u.f u.f) (hσiso : IsIso σ.1)
    (hσ : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t u.f),
      NeronModelInfra.schemeHomOverComp (u.L.mul t x y) σ =
        u.L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ))
    (polarization_condition : ∀ s : ↥(Spec (CommRingCat.of k)), ∃ U : (Spec (CommRingCat.of k)).Opens, s ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (u.f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback σ.1).obj u.pol) ≅
        (Scheme.Modules.pullback (u.f ⁻¹ᵁ U).ι).obj u.pol)) :
    ∃ m : ℕ, m ≠ 0 ∧ NeronModelInfra.schemeHomOverNpow σ m = NeronModelInfra.schemeHomOverId u.f :=
  AutFinT.main u σ hσiso hσ polarization_condition

end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_schemeHomOverNpow_eq_schemeHomOverId_of_isIso_of_pullback_pol_iso_of_isAlgClosed
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.PolarisedAbelianScheme

theorem AlgebraicGeometry.PolarisedAbelianScheme.exists_schemeHomOverNpow_eq_schemeHomOverId_of_isIso_of_pullback_pol_iso_of_isAlgClosed
    {g d n : ℕ} {k : Type} [Field k] [IsAlgClosed k] (u : PolarisedAbelianScheme g d n k)
    (σ : SchemeHomOver u.f u.f) (hσiso : IsIso σ.1)
    (hσ : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t u.f),
      NeronModelInfra.schemeHomOverComp (u.L.mul t x y) σ =
        u.L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ))
    (polarization_condition : ∀ s : ↥(Spec (CommRingCat.of k)), ∃ U : (Spec (CommRingCat.of k)).Opens, s ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (u.f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback σ.1).obj u.pol) ≅
        (Scheme.Modules.pullback (u.f ⁻¹ᵁ U).ι).obj u.pol)) :
    ∃ m : ℕ, m ≠ 0 ∧ NeronModelInfra.schemeHomOverNpow σ m = NeronModelInfra.schemeHomOverId u.f := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_schemeHomOverNpow_eq_schemeHomOverId_of_isIso_of_pullback_pol_iso_of_isAlgClosed.solution
end
