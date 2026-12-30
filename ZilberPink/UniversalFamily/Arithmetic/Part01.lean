import ZilberPink.Siegel.Defs
import ZilberPink.UniversalFamily.Statement

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1.AR
open Matrix Complex SiegelZilberPink NumberField IsDedekindDomain
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ}

abbrev Fld := IntermediateField ℚ ℂ
abbrev Y (g n : ℕ) := Pt g × (SymplecticIndex g → ℝ) × (Fin n → ℂ)
abbrev Cd (g M n : ℕ) := (LevelCharacteristic g M × LevelCharacteristic g M) ⊕ (LevelCharacteristic g M × LevelCharacteristic g M) ⊕ Fin n
def thz (τ : Pt g) (y : SymplecticIndex g → ℚ) (z : Fin g → ℂ) : ℂ :=
  ∑' l : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => l j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ (b + z) - a ⬝ᵥ b / 2)
def xc (M : ℕ) (τ : Pt g) (p : SymplecticIndex g → ℝ) (c : LevelCharacteristic g M) : ℂ := thz τ (fun i => ((c i : ℕ) : ℚ) / M) (per τ p)
def co (M : ℕ) (x : Y g n) : Cd g M n → ℂ
  | .inl c => thetaNull₂ M x.1 c.1 / thetaNull₂ M x.1 c.2
  | .inr (.inl c) => xc M x.1 x.2.1 c.1 / xc M x.1 x.2.1 c.2
  | .inr (.inr j) => ex (x.2.2 j)
def zt (M : ℕ) : ℂ := ex (1 / (8 * M ^ 2))
structure Dm (g n : ℕ) where
  𝔥 : Lie g
  B : Submodule ℚ (SymplecticIndex g → ℚ)
  v₀ : SymplecticIndex g → ℚ
  L : Submodule ℚ (Fin n → ℚ)
  w₀ : Fin n → ℚ
abbrev Dm.BR (D : Dm g n) : Submodule ℝ (SymplecticIndex g → ℝ) := spanOver ℝ (D.B : Set (SymplecticIndex g → ℚ))
abbrev Dm.LC (D : Dm g n) : Submodule ℂ (Fin n → ℂ) := spanOver ℂ (D.L : Set (Fin n → ℚ))
def Dm.Ok (D : Dm g n) : Prop := InSymplecticLieAlgebra₂ D.𝔥 ∧ ∀ A ∈ D.𝔥, ∀ b ∈ D.B, A *ᵥ b ∈ D.B
def Dm.dom (D : Dm g n) : Set (Y g n) := {x | x.1 ∈ domain D.𝔥 ∧ (x.2.1 - fun i => (D.v₀ i : ℝ)) ∈ D.BR ∧
  (x.2.2 - fun j => (D.w₀ j : ℂ)) ∈ D.LC}
def least (x : Y g n) : Set (Y g n) := {x' | ∀ D : Dm g n, D.Ok → x ∈ D.dom → x' ∈ D.dom}
def Dm.Cx (D : Dm g n) (N : ℕ) : Prop := Den (D.𝔥 : Set (Mat g ℚ)) N ∧
  (∃ P : Mat g ℤ, Pᵀ * J (Fin g) ℤ = J (Fin g) ℤ * P ∧ (∀ v, toQ P *ᵥ v ∈ D.B) ∧ ∀ v ∈ D.B, toQ P *ᵥ v = (N : ℚ) • v) ∧
  (∀ i, (D.v₀ i).den ∣ N) ∧ (∀ j, (D.w₀ j).den ∣ N) ∧
  ∃ b : Fin n → Fin n → ℤ, (∀ i j, |b i j| ≤ N) ∧ D.L = Submodule.span ℚ (Set.range fun i j => (b i j : ℚ))
def Small (x : Y g n) (X : ℝ) : Prop := ∃ (D : Dm g n) (N : ℕ), D.Ok ∧ D.dom = least x ∧ D.Cx N ∧ (N : ℝ) ≤ X
def Lift (M : ℕ) (ξ : Cd g M n → ℂ) (x : Y g n) : Prop := x.1 ∈ siegel g ∧ co M x = ξ
section
variable {κ : Type} [Fintype κ]
def ht {k : Fld} [NumberField k] (y : κ → k) : ℝ := (∑ i, Height.logHeight₁ (y i)) / Module.finrank ℚ k
def lrd (k : Fld) [NumberField k] : ℝ := Real.log |(discr k : ℝ)| / Module.finrank ℚ k
def Ine (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → a ∈ O → O.valuation (σ a - a) < 1
def Wt (k : Fld) [NumberField k] (P : ValuationSubring ℂ → Prop) (t : ℝ) : Prop :=
  ∀ S : Finset (HeightOneSpectrum (𝓞 k)), (∀ v ∈ S, ∃ O, P O ∧ ∀ a : 𝓞 k, O.valuation ((a : k) : ℂ) < 1 ↔ a ∈ v.asIdeal) →
    ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) ≤ t * Module.finrank ℚ k
def Mov (ξ ξ' : κ → ℂ) (O : ValuationSubring ℂ) : Prop := ∃ σ, Ine O σ ∧ ξ' = fun i => σ (ξ i)
end
def LC : Prop := ∀ g n, Lev fun M => ∃ c : ℕ, ∀ (x : Y g n) (k : Fld) [NumberField k] (y : Cd g M n → k),
  x.1 ∈ siegel g → (∀ i, (y i : ℂ) = co M x i) → Small x ((Module.finrank ℚ k + ht y + 2) ^ c)
end HypothesesPart1.AR
