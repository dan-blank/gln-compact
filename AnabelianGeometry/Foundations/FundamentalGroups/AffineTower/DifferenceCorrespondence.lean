import Mathlib
import AnabelianGeometry.Foundations.Curves.ConverseTheorem.Defs
import AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.LiftStatement
import AnabelianGeometry.Foundations.FundamentalGroups.AffineTowerLinear.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Add

open B HR ConstantCurveSections RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap

variable {K : Type} [Field K] {p : ℕ}

def Sim (u v : HE.Cl K) : Prop :=
  ∃ c : kF (K := K) p, c ≠ 0 ∧ u = (c : HE.Cl K) * v

def differenceLinearForm {F' : Type} [Field F'] (ι : F' →+* kF (K := K) p) (si : kF (K := K) p →+* kF (K := K) p) (Z : HE.Cl K) :
    Option F' → HE.Cl K
  | some t => Z - (si (ι t) : HE.Cl K)
  | none => 1

def Fit {F' : Type} [Field F'] (ι : F' →+* kF (K := K) p) (si : kF (K := K) p →+* kF (K := K) p)
    (kp : Option F' → HE.Cl K) (Sg : Set (Option F')) (Z : HE.Cl K) (ep : ℤ) : Prop :=
  Z ∉ kF (K := K) p ∧ (ep = 1 ∨ ep = -1) ∧ ∀ x ∈ Sg, ∀ x' ∈ Sg,
    Sim (p := p) (kp x / kp x') ((differenceLinearForm ι si Z x / differenceLinearForm ι si Z x') ^ ep)

variable {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L] [Algebra L A]
  {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A] {T : IntermediateField L A}

end Add

open B HR ConstantCurveSections RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap

end G
end PadicSections
