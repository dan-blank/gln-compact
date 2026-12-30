module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsScheme.Defs
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsHeight.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial NumberField

variable {g M : ℕ}

def levelRootOfUnity (M k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ))

def twistCharacteristic (hM : 0 < M) (k : ℕ) (c : Characteristic g M) : Characteristic g M :=
  (c.1, fun j => ⟨k * (c.2 j : ℕ) % M, Nat.mod_lt _ hM⟩)

def twistScalar (M k : ℕ) (c : Characteristic g M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ∑ j, ((c.1 j : ℕ) : ℂ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℂ) / M)

def TwistBijective : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ), Nat.Coprime k M →
    ∃ σ : Characteristic g M ≃ Characteristic g M, ∀ c, σ c = twistCharacteristic hM k c

end AbcNumberFields.ThetaHeights
