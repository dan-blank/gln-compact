import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisedAbelianScheme.SpreadingOutAutomorphism
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Descent.IsomorphismDirectLimit
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.AbelianSchemes.JacobianDescentToFinitelyGeneratedSubalgebra
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.InvertibleSheaf.TheoremOfTheCube
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.PolarisationKernel.TrivialBaseChange
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso_of_pullback_pol_iso


noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian CerednikDrinfeld.QM

section NoetherianBaseChangeLemmas
open GoodReductionJacobian.RelativeGroupLaw

namespace NoetherianApproxBaseChange

variable {R : Type u} [CommRing R] {R' : Type u} [CommRing R']
variable (ι : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of R))
variable {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

section Endo

variable (φ : A ⟶ A) (hφ : φ ≫ f = f)

open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_comp_eq_comp_of_isIso.NoetherianApproxBaseChange (baseChangeEndo)
@[reassoc (attr := simp)]
theorem baseChangeEndo_fst₂ : baseChangeEndo ι φ hφ ≫ pullback.fst f ι = pullback.fst f ι ≫ φ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem baseChangeEndo_snd₂ : baseChangeEndo ι φ hφ ≫ pullback.snd f ι = pullback.snd f ι :=
  pullback.lift_snd _ _ _

end Endo

section Comparison

variable {S : Type u} [CommRing S] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of S))
variable (j : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) (j' : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R'))
variable (hj : j' ≫ ι = j) (g : X ⟶ A) (hg : IsPullback g p f j)

open FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_pullback_iso.NoetherianApproxBaseChange (baseChangeComparison)
@[reassoc (attr := simp)]
theorem baseChangeComparison_fst : baseChangeComparison ι p j j' hj g hg ≫ pullback.fst f ι = g :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem baseChangeComparison_snd : baseChangeComparison ι p j j' hj g hg ≫ pullback.snd f ι = p ≫ j' :=
  pullback.lift_snd _ _ _

end Comparison

end NoetherianApproxBaseChange

end NoetherianBaseChangeLemmas

namespace FinitelyGeneratedStages

variable {A₀ : Type} [CommRing A₀] {A : Type} [CommRing A] [Algebra A₀ A] (B : Subalgebra A₀ A)

attribute [local simp] FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso.FinitelyGeneratedStages.φ_apply

attribute [local simp] FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso.FinitelyGeneratedStages.g_apply

attribute [local instance] FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso.FinitelyGeneratedStages.instDirectedSystemIdxGCoeRingHomφ

open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso.FinitelyGeneratedStages (Idx)
private def _root_.FinitelyGeneratedStages.sup (i j : Idx B) : Idx B := ⟨i.1 ⊔ j.1, i.2.1.sup j.2.1, le_sup_of_le_left i.2.2⟩

p2m_export "FinitelyGeneratedStages" "sup"
scoped instance : IsDirected (Idx B) (· ≤ ·) :=
  ⟨fun i j => ⟨sup B i j, (le_sup_left : i.1 ≤ i.1 ⊔ j.1), (le_sup_right : j.1 ≤ i.1 ⊔ j.1)⟩⟩

open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso.FinitelyGeneratedStages (g φ)
theorem isDirectLimit (hB : B.FG) : IsDirectLimit (fun i j h => ⇑(φ B i j h)) (fun i => ⇑(g B i)) where
  surj m := by
    refine ⟨⟨B ⊔ Algebra.adjoin A₀ {m}, hB.sup ⟨{m}, by rw [Finset.coe_singleton]⟩, le_sup_left⟩, ⟨m, ?_⟩, rfl⟩
    exact Algebra.mem_sup_right (Algebra.self_mem_adjoin_singleton A₀ m)
  inj i j mi mj h := ⟨sup B i j, (le_sup_left : i.1 ≤ i.1 ⊔ j.1), (le_sup_right : j.1 ≤ i.1 ⊔ j.1), Subtype.ext h⟩
  compatibility _ _ _ _ := rfl

end FinitelyGeneratedStages
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso_of_pullback_pol_iso.FinitelyGeneratedStages"

namespace PolarisationPullbackSpread

open AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

def pbId (N : X.Modules) : (Scheme.Modules.pullback (𝟙 X)).obj N ≅ N :=
  (Scheme.Modules.pullbackId X).app N

open FermatProofs.S_AlgebraicGeometry_Polarisation_KernelTrivial_pullback_of_isPullback.KernelTrivialBaseChange (pbComp)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve (pullbackCongrObjIso)
def isoOfPullbackIso (e : X ≅ Y) (M N : Y.Modules)
    (h : (Scheme.Modules.pullback e.hom).obj M ≅ (Scheme.Modules.pullback e.hom).obj N) : M ≅ N :=
  (pbId M).symm ≪≫ pullbackCongrObjIso e.inv_hom_id.symm M ≪≫ (pbComp e.inv e.hom M).symm ≪≫
    (Scheme.Modules.pullback e.inv).mapIso h ≪≫ pbComp e.inv e.hom N ≪≫ pullbackCongrObjIso e.inv_hom_id N ≪≫ pbId N

scoped instance isIso_ι_top (X : Scheme.{u}) : IsIso (⊤ : X.Opens).ι := by
  have : (⊤ : X.Opens).ι = X.topIso.hom := rfl
  rw [this]; infer_instance

def isoOfRestrictTop {S : Scheme.{u}} (f : X ⟶ S) (U : S.Opens) (hU : U = ⊤) (M N : X.Modules)
    (h : (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj N) : M ≅ N := by
  subst hU
  rw [Scheme.Hom.preimage_top] at h
  exact isoOfPullbackIso (asIso (⊤ : X.Opens).ι) M N h

def restrictIso {S : Scheme.{u}} (f : X ⟶ S) (U : S.Opens) {M N : X.Modules} (h : M ≅ N) :
    (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj M ≅ (Scheme.Modules.pullback (f ⁻¹ᵁ U).ι).obj N :=
  (Scheme.Modules.pullback _).mapIso h

theorem opens_eq_top_of_field {k : Type u} [Field k] (U : (Spec (CommRingCat.of k)).Opens) (s : ↥(Spec (CommRingCat.of k)))
    (hs : s ∈ U) : U = ⊤ := by
  ext x
  constructor
  · intro _; trivial
  · intro _
    have : x = s := Subsingleton.elim x s
    rw [this]; exact hs

def fieldPoint (k : Type u) [Field k] : ↥(Spec (CommRingCat.of k)) :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum k)

end PolarisationPullbackSpread
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso_of_pullback_pol_iso.FinitelyGeneratedStages FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso_of_pullback_pol_iso.PolarisationPullbackSpread"

open scoped TensorProduct
open AlgebraicGeometry.PolarisedAbelianScheme GoodReductionJacobian.RelativeGroupLaw PolarisationPullbackSpread

attribute [local instance] FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso.FinitelyGeneratedStages.instDirectedSystemIdxGCoeRingHomφ
open FermatProofs.S_AlgebraicGeometry_Polarisation_KernelTrivial_pullback_of_isPullback.KernelTrivialBaseChange (pbComp)
open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_comp_eq_comp_of_isIso (NoetherianApproxBaseChange.baseChangeEndo NoetherianApproxBaseChange.comp_baseChangeComparison_eq_baseChangeComparison_comp_baseChangeEndo)
open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso (FinitelyGeneratedStages.Idx FinitelyGeneratedStages.g FinitelyGeneratedStages.nonempty FinitelyGeneratedStages.φ SpreadingOutBaseChange.baseChangeHomOver SpreadingOutBaseChange.isIso_baseChangeEndo SpreadingOutBaseChange.schemeHomOverComp_baseChangeHomOver_mul)
open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_nonempty_iso_tensorUnit_of_pullback_three_slices_of_smoothOfRelativeDimension_one_monoidalV2.TheoremOfTheCubeCurve (pullbackCongrObjIso)
open FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_fg_subalgebra_abelianScheme_closedImmersionBySections_pullback_iso (NoetherianApproxBaseChange.abelianSchemePropertyBundle_baseChange₃ NoetherianApproxBaseChange.baseChangeComparison NoetherianApproxBaseChange.geometricallyConnected_baseChangeStr NoetherianApproxBaseChange.isPullback_baseChangeComparison NoetherianApproxBaseChange.mul_coe_comp_baseChangeComparison)
theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso_of_pullback_pol_iso
    {g d n : ℕ} {k : Type} [Field k] (u : PolarisedAbelianScheme g d n k)
    (σ : SchemeHomOver u.f u.f) (hσiso : IsIso σ.1)
    (hσ : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t u.f),
      NeronModelInfra.schemeHomOverComp (u.L.mul t x y) σ =
        u.L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ))
    (polarization_condition : ∀ s : ↥(Spec (CommRingCat.of k)), ∃ U : (Spec (CommRingCat.of k)).Opens, s ∈ U ∧
      Nonempty ((Scheme.Modules.pullback (u.f ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback σ.1).obj u.pol) ≅
        (Scheme.Modules.pullback (u.f ⁻¹ᵁ U).ι).obj u.pol)) :
    ∃ (R : Subalgebra ℤ k) (_ : R.FG)
      (A₀ : Scheme.{0}) (f₀ : A₀ ⟶ Spec (CommRingCat.of ↥R)) (L₀ : RelativeGroupLaw ↥R f₀)
      (_ : AbelianSchemePropertyBundle ↥R f₀)
      (_ : GeometricallyConnected f₀)
      (M₀ : A₀.Modules) (_ : Scheme.Modules.IsInvertible M₀)
      (σ₀ : SchemeHomOver f₀ f₀) (_ : IsIso σ₀.1)
      (_ : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of ↥R)) (x y : SchemeHomOver t f₀),
        NeronModelInfra.schemeHomOverComp (L₀.mul t x y) σ₀ =
          L₀.mul t (NeronModelInfra.schemeHomOverComp x σ₀) (NeronModelInfra.schemeHomOverComp y σ₀))
      (_ : ∀ s : ↥(Spec (CommRingCat.of ↥R)), ∃ U : (Spec (CommRingCat.of ↥R)).Opens, s ∈ U ∧
        Nonempty ((Scheme.Modules.pullback (f₀ ⁻¹ᵁ U).ι).obj ((Scheme.Modules.pullback σ₀.1).obj M₀) ≅
          (Scheme.Modules.pullback (f₀ ⁻¹ᵁ U).ι).obj M₀))
      (gA : u.A ⟶ A₀) (hg : CategoryTheory.IsPullback gA u.f f₀ (Spec.map (CommRingCat.ofHom R.val.toRingHom))),
      (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t u.f),
        (u.L.mul t x y).1 ≫ gA =
          (L₀.mul (t ≫ Spec.map (CommRingCat.ofHom R.val.toRingHom))
            ⟨x.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, x.2]⟩
            ⟨y.1 ≫ gA, by rw [Category.assoc, hg.w, ← Category.assoc, y.2]⟩).1) ∧
      Nonempty ((Scheme.Modules.pullback gA).obj M₀ ≅ u.pol) ∧
      σ.1 ≫ gA = gA ≫ σ₀.1 := by
  classical
  obtain ⟨R₁, hR₁, A₁, f₁, L₁, hb₁, hgc₁, M₁, hM₁, σ₁, hσiso₁, hσ₁, gA₁, hg₁, hmulc₁, hmod₁, hσc₁⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso u σ hσiso hσ
  obtain ⟨eM⟩ := hmod₁
  have := hgc₁
  have := hb₁.proper
  have := hσiso₁
  have : Nonempty (FinitelyGeneratedStages.Idx R₁) := FinitelyGeneratedStages.nonempty R₁ hR₁

  obtain ⟨U, hsU, ⟨eU⟩⟩ := polarization_condition (fieldPoint k)
  have hU : U = ⊤ := opens_eq_top_of_field U _ hsU
  have eσ : (Scheme.Modules.pullback σ.1).obj u.pol ≅ u.pol := isoOfRestrictTop u.f U hU _ _ eU

  have hfst : hg₁.isoPullback.hom ≫ pullback.fst f₁ (Spec.map (CommRingCat.ofHom R₁.val.toRingHom)) = gA₁ :=
    hg₁.isoPullback_hom_fst
  have hiso : Nonempty
      ((Scheme.Modules.pullback (pullback.fst f₁ (Spec.map (CommRingCat.ofHom R₁.val.toRingHom)))).obj
          ((Scheme.Modules.pullback σ₁.1).obj M₁) ≅
        (Scheme.Modules.pullback (pullback.fst f₁ (Spec.map (CommRingCat.ofHom R₁.val.toRingHom)))).obj M₁) :=
    ⟨isoOfPullbackIso hg₁.isoPullback _ _
      (pbComp hg₁.isoPullback.hom _ _ ≪≫ pullbackCongrObjIso hfst _ ≪≫ pbComp gA₁ σ₁.1 M₁ ≪≫ pullbackCongrObjIso hσc₁.symm M₁ ≪≫
        (pbComp σ.1 gA₁ M₁).symm ≪≫ (Scheme.Modules.pullback σ.1).mapIso eM ≪≫ eσ ≪≫ eM.symm ≪≫
        (pullbackCongrObjIso hfst M₁).symm ≪≫ (pbComp hg₁.isoPullback.hom _ M₁).symm)⟩

  obtain ⟨j, hij, hstage⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_nonempty_iso_pullback_of_nonempty_iso_pullback_of_isDirectLimit
      (FinitelyGeneratedStages.φ R₁) (FinitelyGeneratedStages.g R₁) (FinitelyGeneratedStages.isDirectLimit R₁ hR₁) (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) f₁
      ((Scheme.Modules.pullback σ₁.1).obj M₁) M₁ (hM₁.pullback σ₁.1) hM₁ hiso
  obtain ⟨eStage⟩ := hstage
  have hj : Spec.map (CommRingCat.ofHom (j.1).val.toRingHom) ≫ (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))) = Spec.map (CommRingCat.ofHom R₁.val.toRingHom) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl

  have eσ' : (Scheme.Modules.pullback (NoetherianApproxBaseChange.baseChangeEndo (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))) σ₁.1 σ₁.2)).obj ((Scheme.Modules.pullback (pullback.fst f₁ (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))))).obj M₁) ≅
      (Scheme.Modules.pullback (pullback.fst f₁ (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))))).obj M₁ :=
    pbComp _ _ M₁ ≪≫ pullbackCongrObjIso (NoetherianApproxBaseChange.baseChangeEndo_fst₂ (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))) σ₁.1 σ₁.2) M₁ ≪≫ (pbComp (pullback.fst f₁ (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij)))) σ₁.1 M₁).symm ≪≫ eStage
  refine ⟨j.1, j.2.1, pullback f₁ (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))), pullback.snd f₁ (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))), L₁.baseChange (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))),
    NoetherianApproxBaseChange.abelianSchemePropertyBundle_baseChange₃ (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))) hb₁ (L₁.baseChange _),
    NoetherianApproxBaseChange.geometricallyConnected_baseChangeStr (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))),
    (Scheme.Modules.pullback (pullback.fst f₁ (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))))).obj M₁, hM₁.pullback _,
    SpreadingOutBaseChange.baseChangeHomOver (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))) σ₁, SpreadingOutBaseChange.isIso_baseChangeEndo (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))) σ₁.1 σ₁.2,
    fun t x y => SpreadingOutBaseChange.schemeHomOverComp_baseChangeHomOver_mul (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))) L₁ σ₁ hσ₁ t x y,
    fun s => ⟨⊤, trivial, ⟨restrictIso _ ⊤ eσ'⟩⟩,
    NoetherianApproxBaseChange.baseChangeComparison (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))) u.f _ _ hj gA₁ hg₁,
    NoetherianApproxBaseChange.isPullback_baseChangeComparison (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))) u.f _ _ hj gA₁ hg₁,
    fun t x y => NoetherianApproxBaseChange.mul_coe_comp_baseChangeComparison (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))) u.f _ _ hj gA₁ hg₁ u.L L₁ hmulc₁ t x y,
    ⟨pbComp _ _ M₁ ≪≫ pullbackCongrObjIso (NoetherianApproxBaseChange.baseChangeComparison_fst (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))) u.f _ _ hj gA₁ hg₁) M₁ ≪≫ eM⟩,
    NoetherianApproxBaseChange.comp_baseChangeComparison_eq_baseChangeComparison_comp_baseChangeEndo (Spec.map (CommRingCat.ofHom (FinitelyGeneratedStages.φ R₁ (⟨R₁, hR₁, le_rfl⟩ : FinitelyGeneratedStages.Idx R₁) j hij))) u.f _ _ hj gA₁ hg₁ σ₁.1 σ₁.2 σ.1 σ.2 hσc₁⟩
end
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_fg_subalgebra_abelianScheme_pullback_iso_comp_eq_comp_of_isIso_of_pullback_pol_iso
end FermatProofs
