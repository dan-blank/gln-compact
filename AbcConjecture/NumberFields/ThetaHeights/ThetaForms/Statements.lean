module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaForms.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

def ModularFinite (g M : ℕ) : Prop :=
  ∃ s : Finset (BaseRing g), (modularRing g M : Set (BaseRing g)) =
    Submodule.span (Algebra.adjoin ℚ (Set.range (thetaNull (g := g) M))) (s : Set (BaseRing g))

def ModularTranscendence (g M : ℕ) : Prop :=
  Algebra.trdeg ℚ (modularRing g M) ≤ Fintype.card (BaseIndex g)

def ModularGraded (g M : ℕ) : Prop :=
  ∀ F ∈ modularRing g M, ∃ (D : ℕ) (G : ℕ → BaseRing g),
    (∀ d, G d ∈ modularRing g M ∧ IsFormOfDegree d (G d)) ∧ F = ∑ d ∈ Finset.range D, G d

def ModularRational (g M : ℕ) : Prop :=
  ∀ (ι : Type) (F : ι → BaseRing g), (∀ i, F i ∈ modularRing g M) →
    LinearIndependent (IntermediateField.adjoin ℚ {levelRoot M}) F → LinearIndependent ℂ F

end AbcNumberFields.ThetaHeights
