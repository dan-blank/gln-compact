import AbelianVarieties.MumfordTate.TateForms.Analysis.PuncturedPlane.TaylorBounds
import AbelianVarieties.MumfordTate.TateForms.Heights.SmallAlgebraicIntegers.FiniteFamilies

open Matrix Topology Filter Complex
open UpperHalfPlane hiding I
open PowerSeries hiding exp sin cos
open scoped MatrixGroups Real
noncomputable section
namespace MumfordTateTateForms.Q.Le
open MumfordTateTateForms.V (UniversalCover₂)
variable {K : IntermediateField ℚ ℂ} {n : ℕ}

def Rad (p : ℂ⟦X⟧) : Prop := ∀ t : ℂ, ‖t‖ < 1 → Summable fun j => coeff j p * t ^ j
def HasExponentialExpansion (lq : ℂ → ℂ) (N : ℕ) (h : ℂ → ℂ) (p : ℂ⟦X⟧) : Prop := Rad p ∧ ∀ w, 0 < w.im → At p (exp (lq w / N)) (h w)
abbrev cj (σ : ℂ ≃+* ℂ) (p : ℂ⟦X⟧) : ℂ⟦X⟧ := PowerSeries.map (σ : ℂ →+* ℂ) p
abbrev zs (p : ℤ⟦X⟧) : ℂ⟦X⟧ := PowerSeries.map (Int.castRingHom ℂ) p
def Ari (p : ℂ⟦X⟧) : Prop := (∃ c : ℕ, c ≠ 0 ∧ ∀ j, IsIntegral ℤ (c * coeff j p)) ∧ (Set.range fun σ => cj σ p).Finite
structure Par (rad : ℝ) (lq : ℂ → ℂ) : Prop where
  neg : ∀ w, 0 < w.im → (lq w).re < 0
  uniq : ∀ N p, N ≠ 0 → HasExponentialExpansion lq N 0 p → p = 0
  z : ∃ p, HasExponentialExpansion lq 1 (fun w => rad * exp (I * w)) (zs p)
  inv : ∃ p, HasExponentialExpansion lq 1 (fun w => (1 - rad * exp (I * w))⁻¹) (zs p)
  conv : ∃ M : ℕ, M ≠ 0 ∧ ∀ N, N ≠ 0 → ∃ Ψ : ℂ⟦X⟧ → ℂ⟦X⟧, (∀ σ p, cj σ (Ψ p) = Ψ (cj σ p)) ∧
    (∀ p, Ari p → (∀ σ, Rad (cj σ p)) → HasGeometricCoefficientBound M (Ψ p)) ∧ ∀ h p, HasExponentialExpansion lq N h p → (∀ w, 0 < w.im → h (w + 2 * π) = h w) →
      ∀ w, 0 < w.im → At (Ψ p) (rad * exp (I * w)) (h w)

structure Tors (Δ : Cusped K n) where
  S_eq : Δ.S = {0, 1}
  lq : ℂ → ℂ
  par : Par Δ.rad lq
  per : ∃ g, Δ.ρ g *ᵥ Δ.δ = Δ.δ ∧ ∀ w, 0 < w.im → Δ.κ (w + 2 * π) = g • Δ.κ w
  u : ∀ N : ℕ, ℕ → (Fin n → ZMod N) → UniversalCover₂ Δ.x → ℂ
  p : ∀ N : ℕ, ℕ → (Fin n → ZMod N) → ℂ⟦X⟧
  χ : ∀ N : ℕ, (ℂ ≃+* ℂ) →* ZMod N
  d : ∀ N : ℕ, (ℂ ≃+* ℂ) →* Matrix (Fin n) (Fin n) (ZMod N)
  mod : ∀ N k a, N ≠ 0 → Mod (u N k a)
  mon : ∀ N k a g y, N ≠ 0 → u N k a (g • y) = u N k (md N (Δ.ρ g⁻¹) *ᵥ a) y
  sep : ∀ N a b y, N ≠ 0 → (∀ k, u N k a y = u N k b y) → a = b
  ex : ∀ N k a, N ≠ 0 → HasExponentialExpansion lq N (fun w => u N k a (Δ.κ w)) (p N k a) ∧ Ari (p N k a)
  gal : ∀ N k a σ, N ≠ 0 → cj σ (p N k a) = p N k (χ N σ • d N σ *ᵥ a)
  fix : ∀ N σ, N ≠ 0 → d N σ *ᵥ (fun c => (Δ.δ c : ZMod N)) = fun c => (Δ.δ c : ZMod N)
  character_castHom_compatible : ∀ {M N : ℕ} (h : M ∣ N), N ≠ 0 → ∀ σ, ZMod.castHom h (ZMod M) (χ N σ) = χ M σ
  u_compatible : ∀ {M N : ℕ} (h : M ∣ N), N ≠ 0 → ∀ k, ∃ c : ℚ, ∀ a y,
    u M k (fun i => ZMod.castHom h (ZMod M) (a i)) y = c * u N k ((N / M : ℕ) • a) y

def th2 (τ : ℂ) : ℂ := exp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ
def th3 (τ : ℂ) : ℂ := jacobiTheta₂ 0 τ
def thetaFour (τ : ℂ) : ℂ := jacobiTheta₂ (1 / 2) τ
def tA (τ : ℂ) : ℂ := th2 τ ^ 4
def tB (τ : ℂ) : ℂ := thetaFour τ ^ 4
def tC (τ : ℂ) : ℂ := th3 τ ^ 4
def f0 (τ : ℂ) : ℂ := th3 τ ^ 2
def LambdaComplexDomain : Set ℂ := {τ | 0 < τ.im}
def HasQExpansion₂ (N : ℕ) (F : ℂ → ℂ) (p : ℂ⟦X⟧) : Prop := HasExponentialExpansion (fun τ => π * I * τ) N F p
end MumfordTateTateForms.Q.Le
