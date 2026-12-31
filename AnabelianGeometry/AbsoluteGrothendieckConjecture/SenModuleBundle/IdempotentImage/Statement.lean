import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Statement

namespace AbsoluteGrothendieck.SenModuleBundle.IdempotentImage

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt MvPowerSeries

noncomputable section

def firstHalfCoords {A : Type*} {R : ℕ} (v : Fin (R + R) → A) : Fin R → A := fun i => v (Fin.castAdd R i)

def lastHalfCoords {A : Type*} {R : ℕ} (v : Fin (R + R) → A) : Fin R → A := fun i => v (Fin.natAdd R i)

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def actionScalesByCharacter {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) : Prop :=
  ∀ σ : G, Y.act σ Y.sF = MvPowerSeries.C (S.ι (S.chi σ : ℤ_[p])) * Y.sF

end

end AbsoluteGrothendieck.SenModuleBundle.IdempotentImage
