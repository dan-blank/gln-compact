import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.CechCohomology.InvertibleSheafComparison
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.TwoAffineOpenCover.UnitSectionsStructureSheaf
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.CechCohomology.StructureSheafComparison
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.PlacesOfOpenCover
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothProper.NotAffine
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.FunctionFieldIsCurve
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.SmoothCurves.FunctionFieldFinitelyGenerated
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.FunctionFields.ConstantsOfRationalPlace
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.StichtenothGenusExists
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.CechCohomology.RiemannRoch
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRochSpace.NegativeDegreeVanishing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Curves.RiemannRoch.CanonicalDivisorGenus
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nontrivial_H0_sectionsOf_of_le_eulerChar_sub


universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor H1 IsCurveOver IsCurveOver.deg_eq_one_of_isAlgClosed ell ConstantsAreBase ell_zero_eq_one_of_constantsAreBase baseToFunctionField cechH0 cechH1 placesOf nonempty_linearEquiv_cechH0_and_cechH1_sectionsOf nonempty_linearEquiv_cechH0_and_cechH1 placesOf_union_eq_univ_of_sup_eq_top isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one essFiniteType_functionField constantsAreBase_of_deg_eq_one stichtenothGenusExists_of_isCurveOver cechRiemannRoch_of_genusReached"
p2m_open "AlgebraicCurve"
open CategoryTheory AlgebraicGeometry TopologicalSpace

theorem ne_top_of_not_isAffine_of_isAffineOpen {C : Scheme.{u}} (hC : ¬ IsAffine C) {U : C.Opens}
    (hU : IsAffineOpen U) : U ≠ ⊤ := by
  intro h
  apply hC
  have hT : IsAffineOpen (⊤ : C.Opens) := h ▸ hU
  have : IsAffine (⊤ : C.Opens) := hT
  exact IsAffine.of_isIso C.topIso.inv

theorem nontrivial_H0_sectionsOf_of_le_eulerChar_sub'
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x]
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) (𝒱 : X.TwoAffineOpenCover)
    (h : (Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H1 : ℤ)
        ≤ ((Module.finrank K (𝒱.sectionsOf x M).H0 : ℤ) - Module.finrank K (𝒱.sectionsOf x M).H1)
          - ((Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H0 : ℤ)
              - Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H1)) :
    Nontrivial (𝒱.sectionsOf x M).H0 := by
  let := (AlgebraicCurve.baseToFunctionField x).toAlgebra
  have hcurve : IsCurveOver K X.functionField :=
    isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one x (RingEquiv.refl _) (fun _ => rfl)
  have : Algebra.EssFiniteType K X.functionField := essFiniteType_functionField x
  have hNA := not_isAffine_of_isProper_of_smoothOfRelativeDimension_one x
  have hne0 : 𝒱.U0 ≠ ⊤ := ne_top_of_not_isAffine_of_isAffineOpen hNA 𝒱.isAffineOpen_U0
  have hne1 : 𝒱.U1 ≠ ⊤ := ne_top_of_not_isAffine_of_isAffineOpen hNA 𝒱.isAffineOpen_U1
  have h0 : Nonempty 𝒱.U0 := by
    by_contra hc
    apply hne1
    have hb : 𝒱.U0 = ⊥ := by
      ext z
      simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      exact fun hz => hc ⟨⟨z, hz⟩⟩
    have := 𝒱.sup_eq_top
    rwa [hb, bot_sup_eq] at this
  have h1 : Nonempty 𝒱.U1 := by
    by_contra hc
    apply hne0
    have hb : 𝒱.U1 = ⊥ := by
      ext z
      simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      exact fun hz => hc ⟨⟨z, hz⟩⟩
    have := 𝒱.sup_eq_top
    rwa [hb, sup_bot_eq] at this
  obtain ⟨hcov, hS0, hS1⟩ :=
    placesOf_union_eq_univ_of_sup_eq_top x 𝒱.U0 𝒱.U1 𝒱.sup_eq_top hne0 hne1
  obtain ⟨v₀, hv₀⟩ := hS0
  have : Nonempty (Place K X.functionField) := ⟨v₀⟩
  have hC : ConstantsAreBase K X.functionField :=
    constantsAreBase_of_deg_eq_one v₀ (IsCurveOver.deg_eq_one_of_isAlgClosed v₀)
  have hℓ0 : ell (0 : Divisor K X.functionField) = 1 := ell_zero_eq_one_of_constantsAreBase hC
  obtain ⟨-, hL0, γ, E₀, hγ⟩ := stichtenothGenusExists_of_isCurveOver hC
  have := hL0

  obtain ⟨D, ⟨eM0⟩, ⟨eM1⟩⟩ := nonempty_linearEquiv_cechH0_and_cechH1_sectionsOf 𝒱 x h0 h1 M hM
  obtain ⟨hfin0, hfin1, hrk0, hrk1, hchi, -⟩ := cechRiemannRoch_of_genusReached hγ hcov ⟨v₀, hv₀⟩ hS1 D
  obtain ⟨eO0, eO1, -, -⟩ := Scheme.TwoAffineOpenCover.exists_sectionsOf_unit_equiv_structureSheafSections 𝒱 x
  obtain ⟨⟨eS0⟩, ⟨eS1⟩⟩ := nonempty_linearEquiv_cechH0_and_cechH1 𝒱 x h0 h1
  obtain ⟨-, -, hrk0', hrk1', hchi', -⟩ :=
    cechRiemannRoch_of_genusReached hγ hcov ⟨v₀, hv₀⟩ hS1 (0 : Divisor K X.functionField)
  have eqM0 : Module.finrank K (𝒱.sectionsOf x M).H0 = Module.finrank K ↥(cechH0 (placesOf x 𝒱.U0) (placesOf x 𝒱.U1) D) :=
    eM0.finrank_eq
  have eqM1 : Module.finrank K (𝒱.sectionsOf x M).H1 = Module.finrank K (cechH1 (placesOf x 𝒱.U0) (placesOf x 𝒱.U1) D) :=
    eM1.finrank_eq
  have eqO0 : Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H0
      = Module.finrank K ↥(cechH0 (placesOf x 𝒱.U0) (placesOf x 𝒱.U1) (0 : Divisor K X.functionField)) :=
    (eO0.trans eS0).finrank_eq
  have eqO1 : Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H1
      = Module.finrank K (cechH1 (placesOf x 𝒱.U0) (placesOf x 𝒱.U1) (0 : Divisor K X.functionField)) :=
    (eO1.trans eS1).finrank_eq
  rw [eqM0, eqM1, eqO0, eqO1] at h
  rw [hrk0', hℓ0, map_zero] at hchi'

  have hpos : 0 < Module.finrank K ↥(cechH0 (placesOf x 𝒱.U0) (placesOf x 𝒱.U1) D) := by
    push_cast at h hchi hchi'
    omega
  have : Nontrivial ↥(cechH0 (placesOf x 𝒱.U0) (placesOf x 𝒱.U1) D) := Module.nontrivial_of_finrank_pos hpos
  exact eM0.toEquiv.nontrivial

end AlgebraicCurve

open _root_.AlgebraicCurve _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nontrivial_H0_sectionsOf_of_le_eulerChar_sub.AlgebraicCurve in
theorem solution
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x]
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) (𝒱 : X.TwoAffineOpenCover)
    (h : (Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H1 : ℤ)
        ≤ ((Module.finrank K (𝒱.sectionsOf x M).H0 : ℤ) - Module.finrank K (𝒱.sectionsOf x M).H1)
          - ((Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H0 : ℤ)
              - Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H1)) :
    Nontrivial (𝒱.sectionsOf x M).H0 :=
  nontrivial_H0_sectionsOf_of_le_eulerChar_sub' K x M hM 𝒱 h
end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nontrivial_H0_sectionsOf_of_le_eulerChar_sub
end FermatProofs
section


universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.nontrivial_H0_sectionsOf_of_le_eulerChar_sub
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x]
    (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) (𝒱 : X.TwoAffineOpenCover)
    (h : (Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H1 : ℤ)
        ≤ ((Module.finrank K (𝒱.sectionsOf x M).H0 : ℤ) - Module.finrank K (𝒱.sectionsOf x M).H1)
          - ((Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H0 : ℤ)
              - Module.finrank K (𝒱.sectionsOf x (SheafOfModules.unit X.ringCatSheaf : X.Modules)).H1)) :
    Nontrivial (𝒱.sectionsOf x M).H0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nontrivial_H0_sectionsOf_of_le_eulerChar_sub.solution
end
