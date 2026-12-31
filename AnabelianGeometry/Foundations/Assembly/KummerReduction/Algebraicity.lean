import Mathlib
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Axioms

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE


variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

abbrev LetterTuple (X : Src K) : Type := Idx X.J X.t → Fin (qq X)

def hx (X : Src K) (x : Idx X.J X.t → ℕ) : K := ∏ i, X.h i ^ x i

abbrev WittRingOfSource (X : Src K) (om : TeichmullerMapData X.k p) : Type := TeichmullerWittSubring X.k om (qq X)

abbrev SiV (X : Src K) : Type := Fin 3 → Fin (qq X)

def prj (X : Src K) (j : Fin X.J) (d : LetterTuple X) : SiV X := fun w => d (Sum.inl (j, w))


def BackgroundLetterSet (X : Src K) : Set (SiV X) :=
  {d | ((d 1).val = 0 ∧ (d 2).val = qq X - 1) ∨ ((d 1).val = qq X - 1 ∧ (d 2).val = 0) ∨
    ((d 1).val = qq X - 1 ∧ (d 2).val = qq X - 1)}

def GapLetters (X : Src K) : Set (SiV X) :=
  {d | ((d 0).val = qq X - 1 ∧ (d 1).val = 1 ∧ (d 2).val = qq X - 1) ∨
    ((d 0).val = 1 ∧ (d 1).val = qq X - 1 ∧ (d 2).val = qq X - 1) ∨
    ((d 0).val = qq X - 1 ∧ (d 1).val = qq X - 1 ∧ (d 2).val = 1) ∨
    ((d 0).val = qq X - 1 ∧ (d 1).val = qq X - 1 ∧ (d 2).val = qq X - 1)}

def Slj (X : Src K) (j : Fin X.J) : Set (LetterTuple X) :=
  {d | prj X j d ∈ GapLetters X ∧ ∀ j', j' ≠ j → prj X j' d ∈ BackgroundLetterSet X}

def IsAdditiveModMaximalIdeal {k : Type} [Field k] (om : TeichmullerMapData k p) : Prop :=
  ∀ x y, ‖om.om (x + y) - om.om x - om.om y‖ < 1

variable {X : Src K} {om : TeichmullerMapData X.k p} {W0 : Subring (PadicAlgCl p)}

def FFv (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)) (Sl : Set (SiV X)) (B : ∀ κ, Mv.L κ →ₗ[TruncatedWittModel.PowerQuotientRing W0 (p : W0) κ] Mv.L κ) : Prop :=
  ∀ κ₀, ∃ u : List (SiV X), u ≠ [] ∧ (∀ d ∈ u, d ∈ Sl) ∧ ∀ κ ≤ κ₀,
    ∀ x : Mv.L κ, (B κ x : Mv.A κ) = Mv.ModelWordOperator κ u x

def TgtV (Mv : TruncatedWittModel.Model W0 (p : W0) (SiV X)) : Prop :=
  (∃ Lr : Submodule (TruncatedWittModel.PowerQuotientRing W0 (p : W0) 1) (Mv.A 1), Lr ≤ Mv.L 1 ∧ Module.finrank (TruncatedWittModel.PowerQuotientRing W0 (p : W0) 1) Lr = 2 ∧
    (∀ d, ∀ x ∈ Lr, Mv.T d 1 x ∈ Lr) ∧ (∀ d ∈ GapLetters X, Set.BijOn (Mv.T d 1) Lr Lr) ∧
    (∀ u : List (SiV X), u ≠ [] → (∀ d ∈ u, d ∈ BackgroundLetterSet X) → ∃ x ∈ Lr, Mv.ModelWordOperator 1 u x ≠ 0) ∧
    (∃ u : List (SiV X), u ≠ [] ∧ (∀ d ∈ u, d ∈ BackgroundLetterSet X) ∧
      Module.finrank (TruncatedWittModel.PowerQuotientRing W0 (p : W0) 1) (TruncatedWittModel.StabOn (Mv.ModelWordOperator 1 u) (Mv.L 1)) = 1) ∧
    ∃ u : List (SiV X), u ≠ [] ∧ (∀ d ∈ u, d ∈ GapLetters X) ∧ TruncatedWittModel.StabOn (Mv.ModelWordOperator 1 u) (Mv.L 1) = Lr) ∧
  ∀ e, FFv Mv (GapLetters X) e → (∀ κ, e κ * e κ = e κ) →
    Module.finrank (TruncatedWittModel.PowerQuotientRing W0 (p : W0) 1) (LinearMap.range (e 1)) = 2 →
    ∀ κ (a : LinearMap.range (e κ) →ₗ[TruncatedWittModel.PowerQuotientRing W0 (p : W0) κ] LinearMap.range (e κ)), LinearMap.det a = 1 →
      ∃ g, FFv Mv (GapLetters X) g ∧ ∀ x : LinearMap.range (e κ), e κ (g κ (e κ x)) = (a x : Mv.L κ)

end KummerReductionSourceData
end G
end PadicSections
