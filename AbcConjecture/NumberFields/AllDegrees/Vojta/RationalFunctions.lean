import AbcConjecture.NumberFields.Vojta.RationalFunctions.Statement
import AbcConjecture.NumberFields.AllDegrees.Vojta.FromProductFormula

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.SharpDiscriminant.Rat UniformInequality
open AbcVojtaHyperbolicity (ht)
open AbcNumberFields.V.Rational (specialize Killable Family HasForm)

structure SystemPoint {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k B : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : 𝓞 F) :
    Prop where
  loss : scaleLoss B F ≤ ρ * J
  small : ∀ g, lh (c g) ≤ ρ * J
  size : ∀ l, lh (z l) ≤ τ l * J ∧ τ l ≤ k
  den_ne : evalAt c (z ∘ .inl) den ≠ 0
  rel : ∀ l, evalAt c (z ∘ .inl) den * z (.inr l) = evalAt c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ logNorm M ≤ k * J

def Stages : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    SystemPoint den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * logNorm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* Witt p), k < p → IsUnit (s M) →
      denBar p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      Killable p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    HasForm κ (r * J) fun i => z (.inl (e i))

def CancelPlace : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : 𝓞 F) (X : ℝ), g ≠ 0 → 2 * fieldError F ≤ X →
  ∃ a : 𝓞 F, lh a ≤ X + 1 ∧ X - 1 ≤ logNorm (1 + a * g)

def SmallDifferent : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ δ : 𝓞 F, δ ≠ 0 ∧ lh δ ≤ 3 * fieldError F ∧
  ∀ x : F, (∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) → ∃ x' : 𝓞 F, (x' : F) = δ * x

abbrev Extended (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 3 ⊕ μ ⊕ μ × μ × Bool

def extendedRel {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (Extended α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl _) => X (.inr (.inl 1)) - (1 + X (.inr (.inl 0)) * rename (.inl ∘ .inl) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 2)) * X (.inr (.inr (.inr (b, i, false)))))

def stagePlace {α β μ : Type} (u : α) : ℕ → Extended α β μ
  | 0 => .inr (.inl 1)
  | 1 => .inl (.inl u)
  | _ => .inr (.inl 2)

def stageExponent (a G : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a
  | _ => G

def Denominators : Prop := ∀ (F : Type) [Field F] [NumberField F] (ζ : Type) [Fintype ζ] (z : ζ → F) (ν : ℝ),
  ∑ i, ht (z i) + 2 * fieldError F ≤ ν → ∃ (n : Bool → 𝓞 F) (w : Bool → ζ → 𝓞 F),
    (∀ s, n s ≠ 0 ∧ lh (n s) ≤ ν ∧ ∀ i, (w s i : F) = n s * z i ∧ lh (w s i) ≤ ν) ∧
    (∀ v : InfinitePlace F, (∀ i, v (z i) ≤ 1) → ν - 2 ≤ Real.log (v (n true : F))) ∧
    ∀ S : Finset (FinitePlace F), (∀ v ∈ S, ∀ i, v (z i) ≤ 1) →
      ∑ v ∈ S, -Real.log (v (n false : F)) ≤ finrank ℚ F * (2 * fieldError F)

def DominantSum : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ y : φ → 𝓞 F, (∀ f, lh (y f) ≤ (Fintype.card φ + 2) * fieldError F) ∧
    ∀ (v : InfinitePlace F) f, v (x f) ≤ v (∑ f', y f' * x f')

def CommonPlace : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ (g : φ → 𝓞 F) (U M μ : 𝓞 F), U ≠ 0 ∧ M ≠ 0 ∧ lh M ≤ 4 * fieldError F ∧
    (∀ a ∈ U :: μ :: (Finset.univ.toList.map g), lh a ≤ ∑ f, ht (x f) + (Fintype.card φ + 5) * fieldError F) ∧
    (M : F) = U * (∑ f, g f * x f + μ) ∧ ∀ (w : FinitePlace F) f, w (U * x f) ≤ 1

def CancelPlaceOf : Prop := IdealCovering → CancelPlace
def SmallDifferentOf : Prop := BalancedElement → SmallDifferent
def DenominatorsOf : Prop := BalancedElement → Denominators
def DominantSumOf : Prop := IdealCovering → DominantSum
def CommonPlaceOf : Prop := IdealCovering → BalancedElement → CommonPlace
end AbcNumberFields.DegreeFree.Vojta
