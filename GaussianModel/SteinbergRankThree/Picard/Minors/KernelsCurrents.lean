import GaussianModel.SteinbergRankThree.Picard.Minors.BuildingPowers
import GaussianModel.SteinbergRankThree.Lamination.Space

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function

variable [Datum] {ι κ S : Type} {n : ℕ}

structure Admissible [MulAction (ι → Γ) S] (F : (ι → G) → S → ℝ) : Prop where
  smul (γ : ι → Γ) (g s) : F (γ • g) (γ • s) = F g s
  measurable (s) : Measurable (F · s)
  bounded (s) : ∃ C, ∀ g, |F g s| ≤ C

variable (ι κ) in
abbrev Kernel : Type := (ι → G) → Corner ι → (κ → Pt ι) → ℝ

variable (κ) in
structure Current (M : Mesh ι) where
  map : Kernel ι κ →ₗ[ℝ] ℝ
  null {F : Kernel ι κ} : (∀ g v, F g v ∈ M.null κ v) → map F = 0
  vertical {F : (ι → G) → (κ → Pt ι) → ℝ} : Admissible F → map (fun g _ => F g) = 0
  bound : ∃ (C : ℝ) (S : Finset (Corner ι × (κ → Pt ι))), ∀ F : Kernel ι κ, (∀ g, ∀ s ∈ S, |F g s.1 s.2| ≤ 1) → |map F| ≤ C

structure Diagonal where
  Θ : Corner (Fin 2) → Pt (Fin 2) → Pt (Fin 2) → ℝ
  A : Corner (Fin 2) → Corner (Fin 2) → Pt (Fin 2) → Pt (Fin 2) → ℝ
  Θ_smul (γ : Γ) (v x y) : Θ (γ • v) (γ • x) (γ • y) = Θ v x y
  A_smul (γ : Γ) (v w x y) : A (γ • v) (γ • w) (γ • x) (γ • y) = A v w x y
  finite (u) : {t | Θ ![t, u] ≠ 0 ∨ A ![t, u] ≠ 0}.Finite
  affine (v w y) : AffineOn (fun x => Together ![v, w] ![x, y]) (A v w · y)
  anti {u v w x y} : Together ![u, v, w] ![x, y] → A v w x y - A u w x y + A u v x y = -(A v w y x - A u w y x + A u v y x)

end SteinbergRankThree.Picard.Minors
