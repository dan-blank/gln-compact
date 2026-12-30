module
public import AbcConjecture.NumberFields.SuperellipticCurves.ShapeHeight.Heights.Statements.Places

@[expose] public section

noncomputable section
namespace AbcNumberFields.CurveCount.Frame.Heights
open Polynomial NumberField Height Module AbcNumberFields.CurveCount.Frame

def SplitControl : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (L : Type) [Field L] [NumberField L] (e : Fin M → L),
  Function.Injective e → (∀ j, e j ≠ 0) → (∀ j, e j ≠ 1) → ∀ η : ℝ,
    shapeHeight (∏ j, (X - C (e j))) ≤ η → pointHeight (∏ j, (X - C (e j))) 0 ≤ η →
      pointHeight (∏ j, (X - C (e j))) 1 ≤ η →
        (∀ j, logHeight₁ (e j) ≤ A * (finrank ℚ L + η)) ∧
          ∀ t : L, (∀ j, e j ≠ t) → logHeight₁ t ≤ A * (finrank ℚ L + η + pointHeight (∏ j, (X - C (e j))) t)

def CoeffHeight : Prop := ∀ (L : Type) [Field L] [NumberField L] {M : ℕ} (e : Fin M → L) (i : ℕ),
  logHeight₁ ((∏ j, (X - C (e j))).coeff i) ≤ ∑ j, logHeight₁ (e j) + M * finrank ℚ L * Real.log 2

def SplitsExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (f : F[X]), f.Monic → f.Separable →
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (e : Fin f.natDegree → L),
    Function.Injective e ∧ f.map (algebraMap F L) = ∏ j, (X - C (e j))

def HeightControlOf : Prop :=
  SplitControl → CoeffHeight → LogHeightBaseChange → ShapeHeightMap → SplitsExists → HeightControl

end AbcNumberFields.CurveCount.Frame.Heights
