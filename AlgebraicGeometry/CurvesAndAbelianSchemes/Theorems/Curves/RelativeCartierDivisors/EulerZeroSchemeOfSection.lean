import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.RingTheory.FinitePresentation
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.GenericPointNotInSupport
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IntegralReduced.ReducedOfSmoothOverField
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.OpenComplementFinite
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.InverseIdealModule
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RelativeCartierDivisors.EulerCharacteristicTensor
namespace FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_exists_I_eq_zeroSchemeIdeal_of_ne_zero_of_isProper


universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry TopologicalSpace"

theorem solution
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIrreducible f]
    {k : Type u} [Field k] (x : Spec (CommRingCat.of k) ⟶ S)
    {M : (pullback f x).Modules} (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ (pullback f x).Modules ⟶ M) (hs : s ≠ 0) :
    ∃ (r : ℕ) (D : RelEffCartierDiv f r x), D.I = Scheme.Modules.zeroSchemeIdeal s := by
  classical

  let C : Scheme.{u} := pullback f x
  let c : C ⟶ Spec (CommRingCat.of k) := pullback.snd f x
  have : IsProper c := inferInstance
  have := smoothOfRelativeDimension_isStableUnderBaseChange 1
  have : SmoothOfRelativeDimension 1 c :=
    MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) f x inferInstance
  have : QuasiCompact c := inferInstance

  have : IrreducibleSpace ↥C :=
    GeometricallyIrreducible.geometrically_irreducibleSpace (f := f) x (pullback.fst f x) c
      (IsPullback.of_hasPullback f x)
  have : IsReduced C :=
    isReduced_of_smooth_over_field (g := c) (SmoothOfRelativeDimension.smooth 1 c)
  have : IsIntegral C := isIntegral_of_irreducibleSpace_of_isReduced _

  let I : C.IdealSheafData := Scheme.Modules.zeroSchemeIdeal s
  let g : I.subscheme ⟶ Spec (CommRingCat.of k) := I.subschemeι ≫ c

  have hη : genericPoint C ∉ I.support :=
    Scheme.Modules.IsInvertible.genericPoint_notMem_support_zeroSchemeIdeal hM s hs
  have hfin : (I.support : Set C).Finite := by
    have h := AlgebraicCurve.finite_compl_of_isOpen c I.support.compl ⟨genericPoint _, hη⟩
    simpa [TopologicalSpace.Closeds.coe_compl, compl_compl] using h
  have : Finite ↥(I.subscheme) := by
    have : Finite (I.support : Set C) := hfin.to_subtype
    refine Finite.of_injective (fun z => (⟨I.subschemeι.base z, ?_⟩ : (I.support : Set C))) ?_
    · rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩
    · intro a b hab
      exact I.subschemeι.isClosedEmbedding.injective (congrArg Subtype.val hab)

  have : LocallyQuasiFinite g :=
    LocallyQuasiFinite.of_finite_preimage_singleton g fun y => Set.toFinite _
  have : IsProper g := inferInstance
  have hgfin : IsFinite g := IsFinite.of_isProper_of_locallyQuasiFinite g
  have : Flat g := inferInstance

  have hlofp : LocallyOfFinitePresentation g := by
    have : IsAffine I.subscheme := isAffine_of_isAffineHom g
    rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)]
    have hft : g.appTop.hom.Finite :=
      ((HasAffineProperty.iff_of_isAffine (P := @IsFinite) (f := g)).mp hgfin).2
    let := g.appTop.hom.toAlgebra
    have : Module.Finite Γ(Spec (CommRingCat.of k), ⊤) Γ(I.subscheme, ⊤) := hft
    have : IsNoetherianRing Γ(Spec (CommRingCat.of k), ⊤) :=
      isNoetherianRing_of_ringEquiv k (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
    exact Algebra.FinitePresentation.of_finiteType.mp inferInstance

  obtain ⟨t₀⟩ : Nonempty ↥(Spec (CommRingCat.of k)) := inferInstance
  refine ⟨g.finrank t₀, ⟨I, hgfin, inferInstance, hlofp, fun t => ?_⟩, rfl⟩
  rw [Subsingleton.elim t t₀]
end S_AlgebraicGeometry_RelEffCartierDiv_exists_I_eq_zeroSchemeIdeal_of_ne_zero_of_isProper
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory open AlgebraicGeometry hiding isReduced_of_smooth_over_field

theorem AlgebraicGeometry.RelEffCartierDiv.exists_I_eq_zeroSchemeIdeal_of_ne_zero_of_isProper
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIrreducible f]
    {k : Type u} [Field k] (x : Spec (CommRingCat.of k) ⟶ S)
    {M : (pullback f x).Modules} (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ (pullback f x).Modules ⟶ M) (hs : s ≠ 0) :
    ∃ (r : ℕ) (D : RelEffCartierDiv f r x), D.I = Scheme.Modules.zeroSchemeIdeal s := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_exists_I_eq_zeroSchemeIdeal_of_ne_zero_of_isProper.solution
end
namespace FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_exists_I_eq_zeroSchemeIdeal_of_eulerChar_eq


universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

namespace ZeroSchemeDivisorLemmas

theorem cover_ext {X : Scheme.{u}} (𝒱 𝒲 : X.TwoAffineOpenCover) (h0 : 𝒱.U0 = 𝒲.U0) (h1 : 𝒱.U1 = 𝒲.U1) :
    𝒱 = 𝒲 := by
  cases 𝒱; cases 𝒲; cases h0; cases h1; rfl

end ZeroSchemeDivisorLemmas

set_option maxHeartbeats 6400000 in
open ZeroSchemeDivisorLemmas in
theorem solution
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIrreducible f]
    {k : Type u} [Field k] (x : Spec (CommRingCat.of k) ⟶ S)
    {M : (pullback f x).Modules} (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ (pullback f x).Modules ⟶ M) (hs : s ≠ 0)
    (𝒱 : (pullback f x).TwoAffineOpenCover) (d : ℕ)
    (hχ : (Module.finrank k (𝒱.sectionsOf (pullback.snd f x) M).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf (pullback.snd f x) M).H1
      = (Module.finrank k (𝒱.sectionsOf (pullback.snd f x) (𝟙_ (pullback f x).Modules)).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf (pullback.snd f x) (𝟙_ (pullback f x).Modules)).H1 + d) :
    ∃ D : RelEffCartierDiv f d x, D.I = Scheme.Modules.zeroSchemeIdeal s ∧
      ∃ e : M ≅ D.lineBundle, s ≫ e.hom = D.I.invModuleSection := by
  classical

  obtain ⟨r, ⟨I, hfin, hflat, hlofp, hrk⟩, hD⟩ :=
    RelEffCartierDiv.exists_I_eq_zeroSchemeIdeal_of_ne_zero_of_isProper x hM s hs
  subst hD
  set D : RelEffCartierDiv f r x := ⟨Scheme.Modules.zeroSchemeIdeal s, hfin, hflat, hlofp, hrk⟩ with hDdef

  have hZ : (Scheme.Modules.zeroSchemeIdeal s).IsInvertible := RelEffCartierDiv.isInvertible_I D
  obtain ⟨e, he⟩ := Scheme.Modules.IsInvertible.exists_iso_invModule_zeroSchemeIdeal hM s hZ

  let ι₁ : (𝟙_ (pullback f x).Modules ⊗ D.lineBundle) ≅
      (Scheme.Modules.pullback (𝟙 (pullback f x))).obj M :=
    (λ_ D.lineBundle) ≪≫ e.symm ≪≫ ((Scheme.Modules.pullbackId (pullback f x)).app M).symm
  obtain ⟨𝒱₂, hU0, hU1, ⟨l0⟩, ⟨l1⟩⟩ :=
    Scheme.TwoAffineOpenCover.exists_linearEquiv_sectionsOf_of_iso (pullback.snd f x) (pullback.snd f x)
      (Iso.refl _) (Category.id_comp _) 𝒱 M (𝟙_ (pullback f x).Modules ⊗ D.lineBundle) ι₁
  have h𝒱 : 𝒱₂ = 𝒱 := cover_ext 𝒱₂ 𝒱 (by rw [hU0]; rfl) (by rw [hU1]; rfl)
  subst h𝒱

  have hunit : Scheme.Modules.IsInvertible (𝟙_ (pullback f x).Modules) := Scheme.Modules.isInvertible_unit _
  have hχ2 := RelEffCartierDiv.eulerChar_tensor_lineBundle_eq x D (𝟙_ (pullback f x).Modules) hunit 𝒱₂
  have e0 := l0.finrank_eq
  have e1 := l1.finrank_eq

  have hrd : r = d := by
    have : (r : ℤ) = d := by
      rw [e0, e1] at hχ2
      linarith
    exact_mod_cast this
  subst hrd
  exact ⟨D, rfl, e, he⟩
end S_AlgebraicGeometry_RelEffCartierDiv_exists_I_eq_zeroSchemeIdeal_of_eulerChar_eq
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.RelEffCartierDiv.exists_I_eq_zeroSchemeIdeal_of_eulerChar_eq
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIrreducible f]
    {k : Type u} [Field k] (x : Spec (CommRingCat.of k) ⟶ S)
    {M : (pullback f x).Modules} (hM : Scheme.Modules.IsInvertible M)
    (s : 𝟙_ (pullback f x).Modules ⟶ M) (hs : s ≠ 0)
    (𝒱 : (pullback f x).TwoAffineOpenCover) (d : ℕ)
    (hχ : (Module.finrank k (𝒱.sectionsOf (pullback.snd f x) M).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf (pullback.snd f x) M).H1
      = (Module.finrank k (𝒱.sectionsOf (pullback.snd f x) (𝟙_ (pullback f x).Modules)).H0 : ℤ)
        - Module.finrank k (𝒱.sectionsOf (pullback.snd f x) (𝟙_ (pullback f x).Modules)).H1 + d) :
    ∃ D : RelEffCartierDiv f d x, D.I = Scheme.Modules.zeroSchemeIdeal s ∧
      ∃ e : M ≅ D.lineBundle, s ≫ e.hom = D.I.invModuleSection := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RelEffCartierDiv_exists_I_eq_zeroSchemeIdeal_of_eulerChar_eq.solution
end
