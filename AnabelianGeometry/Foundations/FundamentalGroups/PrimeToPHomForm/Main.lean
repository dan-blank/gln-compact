import Mathlib
import AnabelianGeometry.Foundations.Curves.ConverseTheorem.Defs
import AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.LiftStatement

noncomputable section

namespace PadicSections
namespace G
namespace PrimeToPHomForm

open B HR ConstantCurveSections RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap

variable {K : Type} [Field K] {p : ℕ} {L A : Type} [Field L] [Field A] [Algebra (kF (K := K) p) L]
  [Algebra L A] {L0 : Type} [Field L0] [Algebra L0 L] [Algebra L0 A] [IsScalarTower L0 L A]

def Layer (T Y : IntermediateField L A) : Prop := Y ≤ T ∧ FiniteDimensional L Y

variable {T : IntermediateField L A}

variable (T) in
def ConstantsAdjoinGenerator (g0 : T) : Subfield A :=
  Subfield.closure (Set.range (fun c => ((constantsToIntermediateField (K := K) (p := p) T c : T) : A)) ∪ {(g0 : A)})

def SimpleAdjoinSubfield (g0 : T) : Subfield A := Subfield.closure (Set.range (algebraMap L A) ∪ {(g0 : A)})

def adjoinedGenerator (g0 : T) : SimpleAdjoinSubfield (L := L) g0 := ⟨(g0 : A), Subfield.subset_closure (Or.inr rfl)⟩

def Tm (g0 : T) : Prop :=
  ¬ p ∣ (ConstantsAdjoinGenerator (K := K) (p := p) T g0).relfinrank (SimpleAdjoinSubfield (L := L) g0) ∧
    ∀ W : ValuationSubring (SimpleAdjoinSubfield (L := L) g0), W ≠ ⊤ → W.valuation (adjoinedGenerator g0) < 1 →
      ¬ ∃ t, W.valuation (adjoinedGenerator g0) = (W.valuation t) ^ p


def OnK (si : kF (K := K) p →+* kF (K := K) p) {Y : IntermediateField L A} (pi : Y →+* HE.Cl K) : Prop :=
  ∀ (c : kF (K := K) p) (hc : ((constantsToIntermediateField (K := K) (p := p) T c : T) : A) ∈ Y), pi ⟨_, hc⟩ = (si c : HE.Cl K)

end PrimeToPHomForm

open B HR ConstantCurveSections RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap

end G
end PadicSections
