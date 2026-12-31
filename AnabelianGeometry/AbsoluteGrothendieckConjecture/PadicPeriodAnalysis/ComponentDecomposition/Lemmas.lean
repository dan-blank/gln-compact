import Mathlib
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.TateAlgebra

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition

open Finset

noncomputable section

section PartA

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def classComponentsUnique (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∀ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS),
    (∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) →
    ∑ b ∈ s, S.mono b (f b) = 0 → ∀ b ∈ s, f b = 0

def quotientNormEqMaxComponent (S : W4Base p Cp G) : Prop :=
  W4Norm S → ∀ (s : Finset (padicRationalSpace p S.h)) (f : padicRationalSpace p S.h → S.PS),
    (∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b) →
    (∀ b ∈ s, f b ∈ S.PolydiscTateAlgebra ⊤) →
    ∀ b ∈ s, S.gauss (f b) ≤ S.qnorm (∑ c ∈ s, S.mono c (f c))

end PartA

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition
