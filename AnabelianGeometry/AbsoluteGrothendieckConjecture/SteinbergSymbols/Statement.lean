import Mathlib
namespace AbsoluteGrothendieck.LocalSteinbergForms
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev UnitsModPowers (E : Type) [Field E] (m : ℕ) : Type := Additive (Eˣ ⧸ (powMonoidHom m : Eˣ →* Eˣ).range)
def cls {E : Type} [Field E] (m : ℕ) (x : Eˣ) : UnitsModPowers E m := Additive.ofMul (QuotientGroup.mk x)
def Steinberg {E : Type} [Field E] (b : UnitsModPowers E p →+ UnitsModPowers E p →+ ZMod p) : Prop :=
  ∀ u v : Eˣ, (u : E) + v = 1 → b (cls p u) (cls p v) = 0
def MooreSteinbergUniqueness : Prop := p ≠ 2 → ∀ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E] (ζ : E), IsPrimitiveRoot ζ p →
  ∀ b, Steinberg p b → b ≠ 0 → (∀ x : UnitsModPowers E p, (∀ y, b x y = 0) → x = 0) ∧
    ∀ b', Steinberg p b' → ∃ c : ZMod p, ∀ x y, b' x y = c * b x y

def CupZero (E : IntermediateField ℚ_[p] (PadicAlgCl p)) (m : ℕ) (ζ : E) (x y : UnitsModPowers E m) : Prop :=
  ∃ (x' y' : Eˣ) (α β : PadicAlgCl p) (a c T : E.fixingSubgroup → ZMod m),
    cls m x' = x ∧ cls m y' = y ∧ α ^ m = ((x' : E) : PadicAlgCl p) ∧ β ^ m = ((y' : E) : PadicAlgCl p) ∧
    (∀ σ, σ.1 α = (ζ : PadicAlgCl p) ^ (a σ).val * α) ∧ (∀ σ, σ.1 β = (ζ : PadicAlgCl p) ^ (c σ).val * β) ∧
    IsLocallyConstant T ∧ ∀ σ τ, T (σ * τ) = T σ + T τ + a σ * c τ

def SymAuxiliaryStatement : Prop := p ≠ 2 → ∀ (E : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] E] (ζ : E), IsPrimitiveRoot ζ p →
  ∃ b, Steinberg p b ∧ b ≠ 0 ∧ ∀ x y, b x y = 0 ↔ CupZero p E p ζ x y

end

end AbsoluteGrothendieck.LocalSteinbergForms
