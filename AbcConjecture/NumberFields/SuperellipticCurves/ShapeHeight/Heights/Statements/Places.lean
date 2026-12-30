module
public import AbcConjecture.NumberFields.SuperellipticCurves.ShapeHeight.Statements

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

def ShapeHeightMap : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
  (∀ g : F[X], shapeHeight (g.map (algebraMap F L)) = finrank F L * shapeHeight g) ∧
    ∀ (f : F[X]) (t : F), pointHeight (f.map (algebraMap F L)) (algebraMap F L t) = finrank F L * pointHeight f t

end AbcNumberFields.CurveCount.Frame.Heights
