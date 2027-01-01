import GaussianModel.Foundations.Orbits.WeilInequality

noncomputable section
namespace GaussianFoundations
open Filter Topology Finset MeasureTheory
variable {Z : Flow} {Γ Γ' : Type*} {τ : Γ → Z} {f : Z → ℝ} {m : ℝ} {π : Primes Z}

def Primes.error (π : Primes Z) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' p, Z.pos (π.cls p) * g (Z.pos (π.cls p) - t) - Real.exp t * ∫ u, Real.exp u * g u

def Primes.Riemann (π : Primes Z) : Prop := ∀ g : ℝ → ℝ, Continuous g → HasCompactSupport g → 0 ≤ g →
  (∃ C, ∀ᶠ t in atTop, π.error g t ≤ C * Real.exp (t / 2)) → ∃ C, ∀ᶠ T in atTop, -(C * Real.exp (T / 2)) ≤ ∫ t in T..T + 1, π.error g t

namespace Orbits

def tentFunction₄ (t : ℝ) : ℝ := max (2 - |t|) 0

@[fun_prop] theorem continuous_tentFunction₂ : Continuous tentFunction₄ := by unfold tentFunction₄; fun_prop

variable (τ) in
def Good (p : π.P) (γ : Γ) : Prop := 1 < Z.pos (τ γ) ∧ τ γ = π.cls p ∧ ∀ γ', 1 < Z.pos (τ γ') → π.cls p ∈ Subgroup.zpowers (τ γ') → γ' = γ

theorem exists_pow {a b : Z} (p : 0 < Z.pos a) (q : 0 < Z.pos b) (m : a ∈ Subgroup.zpowers b) : ∃ k : ℕ, a = b ^ k := by
  obtain ⟨k, rfl⟩ := m
  lift k to ℕ using le_of_lt (by simpa [q] using p)
  exact ⟨k, by simp⟩

end GaussianFoundations.Orbits
