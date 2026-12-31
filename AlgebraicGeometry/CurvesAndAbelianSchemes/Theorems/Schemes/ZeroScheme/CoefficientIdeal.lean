import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionZeroScheme
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.RingTheory.LocalProperties.Submodule
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IdealSheaves.OpenCoverGluing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.IdealSheaves.ComapAffineIdeal
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.QuasiCoherent.BasicOpenLocalization
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ZeroScheme.IdealPullbackMonoidal
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite"

noncomputable section

namespace ZeroSchemeLoc

p2m_open "AlgebraicGeometry AlgebraicGeometry.Scheme.Modules"

variable {X : Scheme.{u}} {M : X.Modules} (s : 𝟙_ X.Modules ⟶ M) (U : X.Opens)

def sAt (V : (U : Scheme.{u}).Opens) : Γ(M, U.ι ''ᵁ V) :=
  s.app (U.ι ''ᵁ V) (toUnitSection (U.ι ''ᵁ V) 1)

lemma sAt_top : sAt s U ⊤ = restrictSection s U := rfl

lemma map_sAt {V V' : (U : Scheme.{u}).Opens} (i : V' ⟶ V) :
    M.presheaf.map (U.ι.opensFunctor.map i).op (sAt s U V) = sAt s U V' :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal_monoidalV2.ZeroSchemeLoc.map_sAt s U i

variable {U} in

def coord (φ : M.restrict U.ι ⟶ 𝟙_ (U : Scheme.{u}).Modules) (V : (U : Scheme.{u}).Opens)
    (m : Γ(M, U.ι ''ᵁ V)) : Γ(X, U.ι ''ᵁ V) :=
  ofUnitSection V (φ.app V m)

variable {U} in

def cf (φ : M.restrict U.ι ⟶ 𝟙_ (U : Scheme.{u}).Modules) (V : (U : Scheme.{u}).Opens) :
    Γ(X, U.ι ''ᵁ V) :=
  coord φ V (sAt s U V)

lemma localCoeff_top (φ : M.restrict U.ι ⟶ 𝟙_ (U : Scheme.{u}).Modules) :
    U.topIso.hom.hom (cf s φ ⊤) = coeff s U φ := rfl

variable {U} in

lemma map_coord (φ : M.restrict U.ι ⟶ 𝟙_ (U : Scheme.{u}).Modules) {V V' : (U : Scheme.{u}).Opens}
    (i : V' ⟶ V) (m : Γ(M, U.ι ''ᵁ V)) :
    X.presheaf.map (U.ι.opensFunctor.map i).op (coord φ V m) =
      coord φ V' (M.presheaf.map (U.ι.opensFunctor.map i).op m) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal_monoidalV2.ZeroSchemeLoc.map_coord φ i m

variable {U} in
lemma map_cf (φ : M.restrict U.ι ⟶ 𝟙_ (U : Scheme.{u}).Modules) {V V' : (U : Scheme.{u}).Opens}
    (i : V' ⟶ V) : X.presheaf.map (U.ι.opensFunctor.map i).op (cf s φ V) = cf s φ V' := by
  unfold cf
  rw [map_coord, map_sAt]

variable {U} in

lemma coord_smul (φ : M.restrict U.ι ⟶ 𝟙_ (U : Scheme.{u}).Modules) (V : (U : Scheme.{u}).Opens)
    (r : Γ(X, U.ι ''ᵁ V)) (m : Γ(M, U.ι ''ᵁ V)) :
    coord φ V (r • m) = r * coord φ V m :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc.coord_smul φ V r m

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc (gen)
variable {U} in

lemma coord_smul_gen (τ : M.restrict U.ι ≅ 𝟙_ (U : Scheme.{u}).Modules) (V : (U : Scheme.{u}).Opens)
    (m : Γ(M, U.ι ''ᵁ V)) : coord τ.hom V m • gen τ V = m :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc.coord_smul_gen τ V m

variable {U}

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc (resM')
lemma resM'_sApp {W : X.Opens} (hW : W ≤ U) :
    resM' (U := U) hW (s.app W (toUnitSection W 1)) = sAt s U (U.ι ⁻¹ᵁ W) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal_monoidalV2.ZeroSchemeLoc.resM'_sApp s hW

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc (resX)
def cX (φ : M.restrict U.ι ⟶ 𝟙_ (U : Scheme.{u}).Modules) {W : X.Opens} (hW : W ≤ U) : Γ(X, W) :=
  resX hW (cf s φ (U.ι ⁻¹ᵁ W))

def tX (φ : M.restrict U.ι ⟶ 𝟙_ (U : Scheme.{u}).Modules) {W : X.Opens} (hW : W ≤ U)
    (m : Γ(M, W)) : Γ(X, W) :=
  resX hW (coord φ (U.ι ⁻¹ᵁ W) (resM' hW m))

lemma functionalOn_sectionApp (φ : M.restrict U.ι ⟶ 𝟙_ (U : Scheme.{u}).Modules) {W : X.Opens} (hW : W ≤ U) :
    tX φ hW (s.app W (toUnitSection W 1)) = cX s φ hW := by
  unfold tX cX cf
  rw [resM'_sApp]

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc (resM'_smul resX_resX')
omit s in
lemma functionalOn_smul (φ : M.restrict U.ι ⟶ 𝟙_ (U : Scheme.{u}).Modules) {W : X.Opens} (hW : W ≤ U)
    (r : Γ(X, W)) (m : Γ(M, W)) : tX φ hW (r • m) = r * tX φ hW m := by
  unfold tX
  rw [resM'_smul, coord_smul, map_mul, resX_resX']

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc (eX)
omit s in
lemma functionalOn_smul_generator (τ : M.restrict U.ι ≅ 𝟙_ (U : Scheme.{u}).Modules) {W : X.Opens} (hW : W ≤ U)
    (m : Γ(M, W)) : tX τ.hom hW m • eX τ hW = m :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc.functionalOn_smul_generator τ hW m

lemma coeffOn_dvd (τ : M.restrict U.ι ≅ 𝟙_ (U : Scheme.{u}).Modules) {W : X.Opens} (hW : W ≤ U)
    (t : Γ(M, W) → Γ(X, W)) (ht : ∀ (r : Γ(X, W)) (m : Γ(M, W)), t (r • m) = r * t m) :
    cX s τ.hom hW ∣ t (s.app W (toUnitSection W 1)) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc.coeffOn_dvd s τ hW t ht

lemma map_coeffOn (φ : M.restrict U.ι ⟶ 𝟙_ (U : Scheme.{u}).Modules) {W W' : X.Opens} (hW : W ≤ U)
    (h : W' ≤ W) : X.presheaf.map (homOfLE h).op (cX s φ hW) = cX s φ (h.trans hW) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal_monoidalV2.ZeroSchemeLoc.map_coeffOn s φ hW h

lemma coeffOn_image (φ : M.restrict U.ι ⟶ 𝟙_ (U : Scheme.{u}).Modules) (V : (U : Scheme.{u}).Opens)
    (h : U.ι ''ᵁ V ≤ U) : cX s φ h = cf s φ V :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal_monoidalV2.ZeroSchemeLoc.coeffOn_image s φ V h

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc (Idx)
def piece (j : Idx M) : (j.1.1 : Scheme.{u}).IdealSheafData where
  ideal V := Ideal.span {(id (cf s j.2.hom V.1) : Γ((j.1.1 : Scheme.{u}), V.1))}
  map_ideal_basicOpen V f := by
    rw [Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x => Ideal.span ({x} : Set Γ((j.1.1 : Scheme.{u}), _)))
      (map_cf s j.2.hom (homOfLE ((j.1.1 : Scheme.{u}).basicOpen_le f)))

lemma ideal_piece (j : Idx M) (V : (j.1.1 : Scheme.{u}).affineOpens) :
    (piece s j).ideal V = Ideal.span {(id (cf s j.2.hom V.1) : Γ((j.1.1 : Scheme.{u}), V.1))} :=
  rfl

lemma span_coeffOn_eq (j j' : Idx M) {W : X.Opens} (hj : W ≤ j.1.1) (hj' : W ≤ j'.1.1) :
    Ideal.span {cX s j.2.hom hj} = Ideal.span {cX s j'.2.hom hj'} :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc.span_coeffOn_eq s j j' hj hj'

lemma ideal_comap_piece (j : Idx M) {V : Scheme.{u}} (a : V ⟶ (j.1.1 : Scheme.{u}))
    {W : X.Opens} (hW : W ≤ j.1.1) (hWa : IsAffineOpen W) (Ω : V.affineOpens)
    (hΩ : (Ω : V.Opens) ≤ (a ≫ j.1.1.ι) ⁻¹ᵁ W) :
    ((piece s j).comap a).ideal Ω =
      Ideal.span {((a ≫ j.1.1.ι).appLE W Ω hΩ).hom (cX s j.2.hom hW)} :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc.ideal_comap_piece s j a hW hWa Ω hΩ

lemma comap_piece_eq (j j' : Idx M) {V : Scheme.{u}} (a : V ⟶ (j.1.1 : Scheme.{u}))
    (b : V ⟶ (j'.1.1 : Scheme.{u})) (hab : a ≫ j.1.1.ι = b ≫ j'.1.1.ι) :
    (piece s j).comap a = (piece s j').comap b :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc.comap_piece_eq s j j' a b hab

lemma coeff_eq_coeffOn (φ : M.restrict U.ι ⟶ 𝟙_ (U : Scheme.{u}).Modules) :
    coeff s U φ = cX s φ (le_refl U) :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal_monoidalV2.ZeroSchemeLoc.coeff_eq_coeffOn s φ

variable (hM : Scheme.Modules.IsInvertible M)

open FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc (cover)
def P : X.IdealSheafData :=
  (Scheme.IdealSheafData.exists_comap_eq_of_openCover (cover hM) (fun j => piece s j)
    (fun j j' V a b hab => comap_piece_eq s j j' a b hab)).choose

lemma P_comap (j : Idx M) : (P s hM).comap j.1.1.ι = piece s j :=
  (Scheme.IdealSheafData.exists_comap_eq_of_openCover (cover hM) (fun j => piece s j)
    (fun j j' V a b hab => comap_piece_eq s j j' a b hab)).choose_spec j

lemma ideal_P_self (W : X.affineOpens) (τ : M.restrict W.1.ι ≅ 𝟙_ (W.1 : Scheme.{u}).Modules) :
    (P s hM).ideal W = Ideal.span {cX s τ.hom (le_refl _)} :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc.ideal_P_self s hM W τ

lemma ideal_P_of_le (W : X.affineOpens) (τ : M.restrict W.1.ι ≅ 𝟙_ (W.1 : Scheme.{u}).Modules)
    (Ω : X.affineOpens) (h : (Ω : X.Opens) ≤ W.1) :
    (P s hM).ideal Ω = Ideal.span {cX s τ.hom h} :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc.ideal_P_of_le s hM W τ Ω h

lemma coeffIdeal_le_P (V : X.affineOpens) : coeffIdeal s V.1 ≤ (P s hM).ideal V :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc.coeffIdeal_le_P s hM V

lemma P_le (J : X.IdealSheafData) (hJ : ∀ U : X.affineOpens, coeffIdeal s U.1 ≤ J.ideal U) :
    P s hM ≤ J :=
  _root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq_monoidalV2.ZeroSchemeLoc.P_le s hM J hJ

theorem zeroSchemeIdeal_eq_P : zeroSchemeIdeal s = P s hM :=
  zeroSchemeIdeal_eq_of_isLeast ⟨coeffIdeal_le_P s hM, fun J hJ => P_le s hM J hJ⟩

end ZeroSchemeLoc

end

end S_AlgebraicGeometry_Scheme_Modules_IsInvertible_coeffIdeal_le_and_ideal_zeroSchemeIdeal_eq
end FermatProofs
end
