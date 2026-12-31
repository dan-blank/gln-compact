import Mathlib
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.HeightsAndLattices

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable {O R W : Type} [CommRing O] [CommRing R] [Algebra O R] (D : D6 O R W)

def mu (t : List (R × R)) : R := (t.map fun s => s.1 * s.2).sum

def D6.TensorTermsInLattice (n : ℤ) (t : List (R × R)) : Prop := ∀ s ∈ t, s.1 ∈ D.Λ n ∧ s.2 ∈ D.Λ n

def D6.Y2 : Prop := ∀ (n : ℕ) (N : ℤ) (t : List (R × R)), D.TensorTermsInLattice n t → mu t ∈ D.B N →
  ∃ k k' : W →₀ O, D.HasSupportDepthGe n k ∧ D.HasSupportDepthGe ⌊2 * n - D.l n⌋₊ k' ∧ D.Z (min N (3 * n) - D.l n) (k + k') ∧
  ∀ (M : Type) [AddCommGroup M] [Module O M] (β : R → R → M),
    (∀ a ∈ D.Λ (n - 2 * D.C), ∀ b ∈ D.Λ (n - 2 * D.C), β a b = β b a ∧ (a ∈ D.B (4 * n) → β a b = 0) ∧
      ∀ (c : O), ∀ a' ∈ D.Λ (n - 2 * D.C), β (c • a + a') b = c • β a b + β a' b) →
    (t.map fun s => β s.1 s.2).sum = k.sum fun γ c => c • β (D.g n γ) (D.g n γ)

def D6.G1 : Prop := ∀ n : ℕ, ∀ s ∈ D.Λ n, D.Gen n 0 (s * s)

def D6.G2 : Prop := ∀ (h : ℤ) (t : List (R × R)), D.TensorTermsInLattice 0 t → mu t ∈ D.B h →
  ∃ c : ℕ, ∀ m : ℕ, c ≤ m → D.Gen (m - c) (2 * m + h) (D.p ^ (2 * m) • mu t)

def D6.LatticeHeightComparison : Prop := ∀ h : ℤ, ∀ s ∈ D.Λ 0 ⊓ D.B h, D.p ^ D.C • s ∈ D.Λ (h - D.C)

def D6.LatticeApproximationDensity : Prop :=
  (∀ s ∈ D.H, ∀ N : ℤ, ∃ (m : ℕ) (s' : R), D.p ^ m • s' ∈ D.Λ 0 ∧ s - s' ∈ D.B N) ∧
  ∀ s ∈ D.H', ∀ N : ℤ, ∃ s' ∈ D.H', s - s' ∈ D.B N ∧
    ∃ c : ℕ, ∀ m : ℕ, D.p ^ m • (D.x * s') ∈ D.Λ (m - c) ⊔ D.B ((3 * m / 2 : ℕ) - c)

def D6.All : Prop := D.IsAdmissibleLatticeData ∧ D.Y2 ∧ D.G1 ∧ D.G2 ∧ D.LatticeHeightComparison ∧ D.LatticeApproximationDensity

end Loc
end G
end PadicSections
