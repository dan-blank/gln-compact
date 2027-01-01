import GaussianModel.MaassForms.Line.Frames.LaurentSeries
import GaussianModel.MaassForms.AdicConstants.LargeMatrices.Size

noncomputable section
namespace Maass.Line.Quadratic
open GaussianFoundations Adic Polynomial Filter
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] [CharZero E] (Q : Quadratic ℓ E) (S : Finset (Fin 2 → ℚ))

inductive Built : ℕ → E → Prop
  | zero {n} : Built n 0
  | one {n} : Built n 1
  | sub {a b} : a ∈ S → b ∈ S → Built 1 (Q.pos b - Q.pos a)
  | inv {a b} : a ∈ S → b ∈ S → Built 1 (Q.pos b - Q.pos a)⁻¹
  | neg_one : Built 1 (-1)
  | add {n x y} : Built n x → Built n y → Built (n + 1) (x + y)
  | mul {m n x y} : Built m x → Built n y → Built (m + n) (x * y)

def BuiltSeries (n : ℕ) (g : PowerSeries E) : Prop := ∀ s, Q.Built S (3 * (n + s)) (g.coeff s)

def MulDivDegreeBoundCost (d : ℕ) (h : PowerSeries E) : Prop :=
  ∀ n g, (Q.BuiltSeries S n g → Q.BuiltSeries S (n + d) (g * h)) ∧ (Q.BuiltSeries S n (g * h) → Q.BuiltSeries S (n + d) g)

variable {Q S} {a b : Fin 2 → ℚ} {d e : ℕ} {g h : PowerSeries E} {n : (Fin 2 → ℚ) →₀ ℕ}

theorem Built.mono {x} (h : Q.Built S d x) (l : d ≤ e := by omega) : Q.Built S e x := by simpa [l] using h.mul (.one (n := e - d))

theorem MulDivDegreeBoundCost.mul (x : Q.MulDivDegreeBoundCost S d g) (y : Q.MulDivDegreeBoundCost S e h) : Q.MulDivDegreeBoundCost S (d + e) (g * h) := fun n f => by
  rw [← mul_assoc, ← add_assoc]
  exact ⟨fun b => (y ..).1 ((x ..).1 b), fun b => add_right_comm n e d ▸ (x ..).2 ((y ..).2 b)⟩

end Maass.Line.Quadratic
