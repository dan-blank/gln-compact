import AbcConjecture.NumberFields.Vojta.Effective.Descent.Statement
import AbcConjecture.NumberFields.TorusDescent.Descent
import AbcConjecture.NumberFields.RelativeDiscriminant.Symbols
import AbcConjecture.NumberFields.RelativeDiscriminant.Statement

noncomputable section
namespace AbcNumberFields.Relative
open MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.TorusTowers AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open AbcNumberFields.V.EffSharp.Adjunction (subst)
open AbcVojtaHyperbolicity (ht tower)

section Defs
variable {k : Type} [Field k] {d : ℕ} (𝓛 : Locus (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
def IsState : Prop := EtaleAt (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
def IsTangentBasis (v : Matrix (Fin 𝓛.s) (Fin d) k) : Prop := (∀ i j, v i (𝓛.e j) = if i = j then 1 else 0) ∧
  ∀ b, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, evalAt c a (pderiv (.inr l) (𝓛.R i)) * v b l = 0
end Defs

def EtaleArc : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (T : Finset ι) (ρ : ι → MvPolynomial ι k) (a u : ι → k),
  EtaleAt T ρ a → (∀ i ∉ T, ∑ l, u l * aeval a (pderiv l (ρ i)) = 0) → ∃ γ : ι → PowerSeries k,
    (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧ ∀ i ∉ T, aeval γ (ρ i) = 0

variable (b : ℕ) (G : ℕ → ℕ)

def ZeroState : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : Locus (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k),
  d ≤ b → 𝓛.Size g → IsState 𝓛 c a → 𝓛.s = 0 → ∑ l, ht (a l) + d < G g * height c

def ArcsOrRelation : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g N : ℕ) (𝓛 : Locus (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), d ≤ b → 𝓛.Size g → IsState 𝓛 c a →
  IsTangentBasis 𝓛 c a v → (∀ i, Bounded g (ξ i)) → HasRelation (G g) (G g * height c) (a ∘ 𝓛.e) ∨ HasArcs ξ a v

def StepDown : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d n L Q : ℕ) (x₀ : F)
  (𝓛 : Locus (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.Size (2 ^ 2 ^ L) →
  IsState 𝓛 c (charCoeff k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ excess x₀ →
  ((Q + 2) ^ 2 ^ 2 ^ stepLog d n L : ℕ) * (height c + scaleLoss (2 ^ 2 ^ stepLog d n L) k) ≤ ht x₀ →
  HasRelation (2 ^ 2 ^ stepLog d n L) (ht x₀ / (Q + 1)) (charCoeff k d x₀ ∘ 𝓛.e)

def ZeroStateOf : Prop := ∀ b G G', Four.Step b G G' → Lang.RootHeight G → EtaleParameters b G → ZeroState b G'
def ArcsOrRelationOf : Prop := EtaleArc → ∀ b G G', Four.Step b G G' → QuotHeight G → EtaleParameters b G →
  ArcsOrRelation b G'
end AbcNumberFields.Relative
