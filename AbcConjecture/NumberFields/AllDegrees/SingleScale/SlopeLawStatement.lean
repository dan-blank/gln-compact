import AbcConjecture.NumberFields.AllDegrees.SingleScale.Scale
import AbcConjecture.NumberFields.AllDegrees.SlopeLawStatements

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app shA Sep)
open AbcNumberFields.E.Scale (AdmissibleWeights)
open AbcNumberFields.G (Blk BlockVariableName)
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

section
variable {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : Anchor K dep τ} (V : a.Vals)
def TopAt : Prop := ∀ z (x : LatticeWord (G.Atom dep (ι → K.C → ℤ))), a.Adm z → x.All a.IsAdmissibleAtomAtScale → wordSize₂ x ≤ K.Q → a.Ψ z (x.eval V.val) ≤ K.er 2 * K.J
def ConAt : Prop := ∀ (z : ι → K.C → ℤ) (l : ι) (u : A.O) (G : ℕ) (g b : ℝ) (s : Blk dep → ℝ≥0), a.Adm z → dep l = 1 →
  K.val (z l) ≠ 0 → u ∣ K.val (z l) → logNorm (u ^ G) = G * logNorm u → g ≤ K.Q → G ≤ g * K.sig → g * K.sig ≤ G + 1 →
  (∀ β, s β = if AbcNumberFields.G.Blk.l β = l then 1 else 0) →
  A.B.lenOff a.q (u ^ G) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.er 2 * K.J
end

def WordTop : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, TopAt V
def Congruence : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, ConAt V
end AbcNumberFields.DegreeFree.Layer
