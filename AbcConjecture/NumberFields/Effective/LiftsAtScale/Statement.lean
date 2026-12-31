module
public import AbcConjecture.Foundations.JetTheory.Lifts.Averaging
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Lift
public import AbcConjecture.Foundations.JetTheory.Lifts.InductionStages

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
variable {A : Arith} (d : Degree A) (n C₀ : ℕ)
variable {n C₀}
variable (n C₀)
variable {n C₀}
def _root_.AbcNumberFields.LiftsT.AtSize {s : Sc} (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) (x : ∀ p : PrimeWindow₂ C₀ s.J, (NameSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, HasSize s.J z L → ∃ y, IsRat d y ((AbcNumberFields.LiftsT.tt s) + 1) D ∧ AbcNumberFields.LiftsT.IsLift 𝒮 ε ε y x L
def _root_.AbcNumberFields.LiftsT.slope (s : Sc) : ℝ := (1 + 3 / √(AbcNumberFields.LiftsT.tt s)) * lo (AbcNumberFields.LiftsT.eta s) s.lam * wd (AbcNumberFields.LiftsT.eta s)
variable (n C₀)
def _root_.AbcNumberFields.LiftsT.SizedLifts (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) (z : ℝ), 10 * s.Del n C₀ ≤ z →
  z ≤ C₁ * s.J → AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.G j) z ((AbcNumberFields.LiftsT.er s) a) ((AbcNumberFields.LiftsT.slope s) * j * z + s.lam ^ c)
end AbcFoundations.JetTheory
