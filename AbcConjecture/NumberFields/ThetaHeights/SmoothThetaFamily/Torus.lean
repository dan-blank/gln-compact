module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix MvPolynomial Complex

variable {g : ℕ}

def thetaFunctionVector (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : Characteristic g N → ℂ :=
  fun c => thetaFunction N τ z c

def latticePoint (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (τ *ᵥ fun j => (p j : ℂ)) + fun j => (q j : ℂ)

def torsionPoint (τ : Matrix (Fin g) (Fin g) ℂ) (K : ℕ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (K : ℂ)⁻¹ • latticePoint τ p q

def ThetaProportional (N : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (z z' : Fin g → ℂ) : Prop :=
  ∃ κ : ℂ, κ ≠ 0 ∧ thetaFunctionVector N τ' z' = κ • thetaFunctionVector N τ z

def SameClass (M N : ℕ) (c c' : Characteristic g M) : Prop :=
  ∀ j, ((M / N : ℕ) : ℤ) ∣ ((c.1 j : ℕ) : ℤ) - (c'.1 j : ℕ) ∧
    ((M / N : ℕ) : ℤ) ∣ ((c.2 j : ℕ) : ℤ) - (c'.2 j : ℕ)

def ThetaQuasiPeriodic : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (p q : Fin g → ℤ)
    (c : Characteristic g N), τ.IsSymm →
    thetaFunction N τ (z + latticePoint τ p q) c =
      exp (-(Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ))) -
          2 * Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) +
          2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (q j : ℂ))) *
        thetaFunction N τ z c

def ThetaNullsGiveTorsionValues : Prop :=
  ∀ (g N M : ℕ) (τ τ' : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ), 0 < M → N ∣ M →
    τ.IsSymm → τ'.IsSymm → NullProportional M τ τ' →
      ThetaProportional N τ τ' (torsionPoint τ M p q) (torsionPoint τ' M p q)

def ThetaVectorNonzeroEven : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 0 < N → 2 ∣ N → Siegel τ →
    thetaFunctionVector N τ z ≠ 0

def ThetaMapImmersionEven : Prop :=
  ∀ (g N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), 0 < N → 2 ∣ N → Siegel τ →
    LinearIndependent ℂ fun s : Option (Fin g) =>
      s.elim (thetaFunctionVector N τ z) fun j c =>
        fderiv ℂ (fun w => thetaFunction N τ w c) z (Pi.single j 1)

def ThetaTorsionDenseEven : Prop :=
  ∀ g N k : ℕ, 0 < N → 2 ∣ N → 0 < k → ∃ m : ℕ, 0 < m ∧
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (G : MvPolynomial (Characteristic g N) ℂ), Siegel τ →
      G.IsHomogeneous k → (∀ p q, eval (thetaFunctionVector N τ (torsionPoint τ m p q)) G = 0) →
        ∀ z, eval (thetaFunctionVector N τ z) G = 0

end AbcNumberFields.ThetaHeights
