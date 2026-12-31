import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

theorem ps_aux {P R X : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [AddCommGroup R] [TopologicalSpace X] {Φ : P → R}
    (hΦ : IsLocallyConstant Φ) (j : ℕ) (k : Fin j → X → P) (hk : ∀ i, Continuous (k i)) (g : X → P) (hg : Continuous g) :
    IsLocallyConstant fun z => IteratedDifference₃ (List.ofFn fun i => k i z) Φ (g z) := by
  induction j generalizing g with
  | zero => exact hΦ.comp_continuous hg
  | succ j ih =>
    simp only [List.ofFn_succ]
    exact (ih _ (fun i => hk i.succ) _ (hg.mul (hk 0))).sub (ih _ (fun i => hk i.succ) _ hg)

end ProPGrothendieck.MeasureValuedCocycles
