import GaussianModel.AbcAndZeta.Vojta.AuxiliaryPolynomial.Level
import GaussianModel.AbcAndZeta.Vojta.AuxiliaryPolynomial.GibbsWeight
import ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittJet
open ENNReal (ofReal)
open scoped ENNReal

noncomputable section

variable {σ K : Type*} [Field K] {ω : σ → ℕ} {β : ℝ}

namespace JetCount

variable [Fintype σ]

variable (ω β) in
def expectedCard (B : Set (σ →₀ ℕ)) : ℝ≥0∞ :=
  ∑' a : B, ∏ v with ω v ≠ 0, geometricProb (ω v * β) (a.1 v)

variable {Q Q' : MvPolynomial σ K → Prop} {c c' : ℝ≥0∞}

variable (ω β) in
def ExpectedConditionCountLECost (Q : MvPolynomial σ K → Prop) (c : ℝ≥0∞) : Prop :=
  ∃ (κ : Type) (L : κ → Module.End K (MvPolynomial σ K)) (B : κ → Set (σ →₀ ℕ)),
    (∀ k s, weightLE K ω s ∈ (L k).invtSubmodule) ∧ ∑' k, expectedCard ω β (B k) ≤ c ∧
    ∀ P, (∀ k, ∀ a ∈ (L k P).support, a ∉ B k) → Q P

namespace ExpectedConditionCountLECost

theorem comp (h : ExpectedConditionCountLECost ω β Q c) {Φ : Module.End K (MvPolynomial σ K)}
    (hΦ : ∀ s, weightLE K ω s ∈ Φ.invtSubmodule) : ExpectedConditionCountLECost ω β (fun P ↦ Q (Φ P)) c :=
  have ⟨κ, L, B, keeps, cost, ensures⟩ := h
  ⟨κ, fun k ↦ L k ∘ₗ Φ, B, fun k s ↦ Module.End.invtSubmodule.comp _ (keeps k s) (hΦ s), cost,
    fun P ↦ ensures (Φ P)⟩

end ExpectedConditionCountLECost

variable {A : Type*} {y : ℝ≥0∞}

variable {p m : ℕ} [NeZero p] {ι : Type*} [Fintype ι]

end JetCount
