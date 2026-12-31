import AbcConjecture.NumberFields.Effective.Scale.AuxiliaryPrimeLattice
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthDefs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

section
variable {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : Anchor K dep τ} (V : a.Vals)
def ConAt : Prop := ∀ (z : ι → ℤ) (l : ι) (u : ℕ) (g b : ℝ) (s : Blk dep → ℝ≥0), a.Adm z → dep l = 1 → 0 < z l → (u : ℤ) ∣ z l →
  0 ≤ g → g ≤ K.Q → (∀ β, s β = if G.Blk.l β = l then 1 else 0) →
  Steps.lenAt A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.er 2 * K.J
end

def Congruence : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Std → Shape K dep τ → ∀ V : a.Vals, ConAt V
end AbcNumberFields.E.Scale
