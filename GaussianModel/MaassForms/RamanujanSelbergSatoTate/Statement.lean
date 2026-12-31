import GaussianModel.MaassForms.Statement

noncomputable section
namespace Maass.Statement
open UpperHalfPlane Filter Topology Finset Polynomial
open scoped Laplacian Real

structure IsSteinberg (N ℓ : ℕ) (f : ℍ → ℂ) (a : ℕ → ℂ) : Prop extends IsNewform N f a where
  prime : ℓ.Prime
  dvd : ℓ ∣ N
  not_dvd : ¬ℓ ^ 2 ∣ N

def satake (c : ℂ) : ℂ := (c + (c ^ 2 - 4) ^ (1 / 2 : ℂ)) / 2

abbrev Unramified (N : ℕ) := {p : ℕ // p.Prime ∧ ¬p ∣ N}

def symmetricFactor (a : ℕ → ℂ) (m : ℕ) (s : ℂ) (p : ℕ) : ℂ := (∏ j ∈ range (m + 1), (1 - satake (a p) ^ (m - 2 * j : ℤ) / p ^ s))⁻¹

def Ramanujan : Prop := ∀ N ℓ f a, IsSteinberg N ℓ f a → ∀ p : Unramified N, ∃ θ : ℝ, a p = 2 * Real.cos θ

def PowerObeysRiemann (N : ℕ) (a : ℕ → ℂ) (m r : ℕ) : Prop := ∃ L : ℂ → ℂ, DifferentiableOn ℂ L {s | 0 < s.re} ∧
  (∀ s : ℂ, 1 < s.re → HasProd (fun p : Unramified N => symmetricFactor a m s p) (L s / (s - 1) ^ r)) ∧
  ∀ s : ℂ, 0 < s.re → L s = 0 → s.re = 1 / 2

def SymmetricPowers : Prop := ∀ N ℓ f a, IsSteinberg N ℓ f a → ∀ m > 0, PowerObeysRiemann N a m 0

def SatoTate : Prop := ∀ N ℓ f a, IsSteinberg N ℓ f a → ∀ x y : ℝ, -2 ≤ x → x ≤ y → y ≤ 2 →
  Tendsto (fun n : ℕ => (#{p ∈ n.primesBelow | x ≤ (a p).re ∧ (a p).re ≤ y} / #n.primesBelow : ℝ)) atTop
    (𝓝 (∫ t in x..y, √(4 - t ^ 2) / (2 * π)))

end Maass.Statement
