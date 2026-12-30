module
public import AbcConjecture.NumberFields.Vojta.SharpDiscriminant.Ultralimit.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Sharp.Cartan
open Module AbcVojtaHyperbolicity Filter AbcNumberFields.V.Sharp.Limit

def place (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime := ⟨q.2⟩; Rat.AbsoluteValue.padic q

def Free {𝒮 : Setting} (X : Sheet 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v

def bound (𝒮 : Setting) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp (-μ * 𝒮.J i)) fun _ => 1

end AbcNumberFields.V.Sharp.Cartan
