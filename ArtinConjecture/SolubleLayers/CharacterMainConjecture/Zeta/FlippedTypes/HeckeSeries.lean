import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TestFunctions

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip
variable {K : Type} [Field K] [NumberField K] (Cn : Set (Pl K)) {d : ℕ} (Φ : Fin d → K →+* ℂ) (e e' : Fin d → ℕ)

def transform (φ : K × UnitsAt Cn → ℂ) (x : K) : ℂ := vol Cn * mean fun y : UnitsAt Cn => φ (x, y) * psi Cn (x / y.1)

structure IsCts {R : Type} [NormedField R] (Po Et : Set (Pl K)) (f : K × K → R) : Prop where
  supp : ∃ M : ℕ, 0 < M ∧ ∀ x y, f (x, y) ≠ 0 →
    Near Cnᶜ 1 (M * x) 0 ∧ (∀ v ∈ Et, v.valuation K x = 1) ∧ ∀ v ∈ Po, v.valuation K y = 1
  cont : ∀ ε > 0, ∃ M : ℕ, 0 < M ∧ ∀ x x' y y', Near Cnᶜ M x x' → Near Po M y y' → ‖f (x, y) - f (x', y')‖ ≤ ε

end ArtinSoluble.C.Zeta.Flip
