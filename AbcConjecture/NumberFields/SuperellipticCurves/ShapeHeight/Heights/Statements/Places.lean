module
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.CurveCount.Frame.Heights
open Polynomial NumberField Height Module AbcNumberFields.CurveCount.Frame

def ArchBaseChange : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (φ : InfinitePlace F → ℝ), ∑ w : InfinitePlace L, (w.mult : ℝ) * φ (w.comap (algebraMap F L)) =
    finrank F L * ∑ v : InfinitePlace F, (v.mult : ℝ) * φ v

def FiniteBaseChange : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), x ≠ 0 →
    ∑ᶠ w : FinitePlace L, Real.log (⨆ i, w (algebraMap F L (x i))) =
      finrank F L * ∑ᶠ v : FinitePlace F, Real.log (⨆ i, v (x i))

def LogHeightBaseChange : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), logHeight (fun i => algebraMap F L (x i)) = finrank F L * logHeight x

def LogHeightBaseChangeOf : Prop := ArchBaseChange → FiniteBaseChange → LogHeightBaseChange

end AbcNumberFields.CurveCount.Frame.Heights
