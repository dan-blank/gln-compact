import AbelianVarieties.MumfordTate.TateForms.Algebra.DividedDerivatives.GaussianCentres

open MvPolynomial Filter Metric Complex Topology Asymptotics
noncomputable section
namespace MumfordTateTateForms.AS
local notation "ℤi" => GaussianInt
local notation "ιc" => GaussianInt.toComplex

structure Ser (m : ℕ) (ρ : Type) where
  (c M : ℕ) (M_ne : M ≠ 0) (Ψ : Polynomial ℤi) (D : MvPolynomial (Fin m) ℤi) (f : ρ → ℕ → MvPolynomial (Fin m) ℤi)
  (R δ θ : ℝ) (G : ρ → ℂ × (Fin m → ℂ) → ℂ)
  Ψ_zero : Ψ.coeff 0 = 0
  imm : ∀ y ∈ ball (0 : ℂ) R, cv Ψ.derivative M y ≠ 0
  f_deg : ∀ p j, (f p j).totalDegree ≤ c * (j + 1)
  δ_pos : 0 < δ
  θ_lt : θ < R
  D_bd : ∀ v ∈ ball (0 : Fin m → ℂ) 2, δ ≤ ‖eval₂ ιc v D‖ ∧ ‖eval₂ ιc v D‖ ≤ θ * δ
  G_an : ∀ p, AnalyticOnNhd ℂ (G p) (ball 0 R ×ˢ ball 0 2)
  G_eq : ∀ p, ∀ v ∈ ball (0 : Fin m → ℂ) 2, ∀ᶠ y in 𝓝 (0 : ℂ),
    HasSum (fun j => eval₂ ιc v (f p j) / eval₂ ιc v D ^ (j + 1) * cv Ψ M y ^ j) (G p (y, v))

namespace Ser
variable {m : ℕ} {ρ : Type} (S : Ser m ρ)
def Jet (w : ℕ) (p : ρ) (y : ℂ) (v : Fin m → ℂ) (J : MvPolynomial (Option (Fin m)) ℂ) : Prop :=
  (fun t : ℂ × (Fin m → ℂ) => S.G p ((y, v) + t) - eval (fun i => i.elim (cv S.Ψ S.M (y + t.1) - cv S.Ψ S.M y) t.2) J) =O[𝓝 0] fun t => ‖t‖ ^ w
def pt (B κ β l L : ℕ) (y : ℂ) (v : Fin m → ℂ) : CentreVariables m B → ℂ :=
  Sum.elim (fun i => i.elim (cv S.Ψ S.M y) v) (cen B κ l L y I (β : ℂ)⁻¹ (eval₂ ιc v S.D)⁻¹ v)
def Alg (w B κ β l L : ℕ) (p : ρ) (F : MvPolynomial (CentreVariables m B) ℤ) : Prop :=
  ∀ (A : Type) [CommRing A] (ι : ℤi →+* A) (𝔪 : Ideal A) (b d : A) (x : CentreVariables m B → A) (n : ℕ), β * b - 1 ∈ 𝔪 ^ w →
    eval₂ ι (fun ν => x (.inl (some ν))) S.D * d - 1 ∈ 𝔪 ^ w → AtCen κ l L ι 𝔪 b d x →
    S.M * x (.inl none) - S.Ψ.eval₂ ι (x (.inr (.inl 0))) ∈ 𝔪 → x (.inr (.inl 0)) ^ κ ^ (B + 2) ∈ 𝔪 ^ w → κ ^ (B + 2) + w ≤ n →
    aeval x F - ∑ j ∈ Finset.range n, eval₂ ι (fun ν => x (.inl (some ν))) (S.f p j) * d ^ (j + 1) * x (.inl none) ^ j ∈ 𝔪 ^ w
end Ser

def JetProperty : Prop := ∀ (w m : ℕ) (ρ : Type) (S : Ser m ρ) p y v, ‖y‖ < S.R → ‖v‖ < 2 → ∃ J, S.Jet w p y v J

end MumfordTateTateForms.AS
