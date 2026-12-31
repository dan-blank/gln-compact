import Mathlib
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Reduction
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.GeometricModel
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing

noncomputable section

namespace PadicSections
namespace G
namespace WittFunctionFieldModel

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q : ℕ)

abbrev ConstructionWittRing : Type := TeichmullerWittSubring k om q

abbrev WittLevelRing (κ : ℕ) : Type := PowerQuotientRing (ConstructionWittRing om q) (p : ConstructionWittRing om q) κ

def tk (a : k) : ConstructionWittRing om q :=
  if h : om.om (algebraMap k (AlgebraicClosure k) a) ∈ TeichmullerWittSubring k om q then ⟨_, h⟩ else 0

def coefficientwiseWittLift (κ : ℕ) (P : k[X]) : (WittLevelRing om q κ)[X] :=
  P.sum (fun n c => monomial n (Ideal.Quotient.mk _ (tk om q c)))

def TeichmullerLiftedPoints (κ : ℕ) (Fs : Finset k) : Finset (WittLevelRing om q κ) :=
  Fs.image (fun a => Ideal.Quotient.mk _ (tk om q a))

abbrev A0k (κ : ℕ) (Fs : Finset k) : Type := A0 (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)

def LevelPolynomialLift (κ : ℕ) (Fs : Finset k) (Fb : Polynomial (Polynomial k)) : (A0k om q κ Fs)[X] :=
  Fb.sum (fun n c => monomial n (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (coefficientwiseWittLift om q κ c)))

abbrev LevelAdjoinRootRing (κ : ℕ) (Fs : Finset k) (Fb : Polynomial (Polynomial k)) : Type :=
  AdjoinRoot (LevelPolynomialLift om q κ Fs Fb)

variable (κ : ℕ) (Fs : Finset k) (Fb : Polynomial (Polynomial k))

def yk : LevelAdjoinRootRing om q κ Fs Fb := AdjoinRoot.of _ (yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs))

def levelAdjoinedRoot : LevelAdjoinRootRing om q κ Fs Fb := AdjoinRoot.root _

def IsFrobeniusLift (si : LevelAdjoinRootRing om q κ Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb) : Prop :=
  (∀ c, si (algebraMap (WittLevelRing om q κ) _ c) = algebraMap (WittLevelRing om q κ) _ c) ∧
  si (yk om q κ Fs Fb) = yk om q κ Fs Fb ^ q ∧
  ∃ b, si (levelAdjoinedRoot om q κ Fs Fb) - levelAdjoinedRoot om q κ Fs Fb ^ q = (p : LevelAdjoinRootRing om q κ Fs Fb) * b

def RedSpec (r : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb) : Prop :=
  (∀ c, r (algebraMap (WittLevelRing om q (κ + 1)) _ c) = algebraMap (WittLevelRing om q κ) _ (TruncatedWittModel.red _ _ κ c)) ∧
  r (yk om q (κ + 1) Fs Fb) = yk om q κ Fs Fb ∧ r (levelAdjoinedRoot om q (κ + 1) Fs Fb) = levelAdjoinedRoot om q κ Fs Fb

variable {q κ Fs Fb}

open Function in
def Facts (q : ℕ) (Fs : Finset k) (Fb : Polynomial (Polynomial k)) : Prop :=
  (∀ κ, ∃ si : LevelAdjoinRootRing om q κ Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb, IsFrobeniusLift om q κ Fs Fb si ∧
    Bijective (fun b : Fin q → LevelAdjoinRootRing om q κ Fs Fb => ∑ i, si (b i) * yk om q κ Fs Fb ^ (i : ℕ))) ∧
  ∀ κ, ∃ r : LevelAdjoinRootRing om q (κ + 1) Fs Fb →+* LevelAdjoinRootRing om q κ Fs Fb, RedSpec om q κ Fs Fb r

variable [NeZero q]

end WittFunctionFieldModel
end G
end PadicSections
