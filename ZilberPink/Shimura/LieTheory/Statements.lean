import ZilberPink.Shimura.Reduction
import ZilberPink.AbelianType.Statements.ZilberPink

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.Lie
open Matrix Complex
variable {n : ℕ} (L : LieLat n)

def br (R : Type) [CommRing R] (x y : Fin n → R) : Fin n → R := ad L R x *ᵥ y
def Sub {R : Type} [Field R] (U : Submodule R (Fin n → R)) : Prop := ∀ x ∈ U, ∀ y ∈ U, br L R x y ∈ U
def Aut {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) R) : Prop := IsUnit g ∧ ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g

def qf (J : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := -(killingFormMatrix L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))
def pp (J : Fin n → ℝ) : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (mulVecLin (1 + ad L ℝ J ^ 2))
def ball (J : Fin n → ℝ) : Set (Fin n → ℝ) := {b ∈ pp L J | (qf L J * (1 - ad L ℝ b ^ 2)).PosDef}
def Phi (J b : Fin n → ℝ) : Fin n → ℝ := ((1 - ad L ℝ b)⁻¹ * (1 + ad L ℝ b)) *ᵥ J
def xi (J b : Fin n → ℝ) : Fin n → ℂ := cc b + I • cc (br L ℝ J b)
def ex2 (x : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := 1 + ad L ℂ x + (2 : ℂ)⁻¹ • ad L ℂ x ^ 2
def HarishChandraEmbedding : Prop := ∀ n (L : LieLat n), ∀ J ∈ pts L, Set.BijOn (Phi L J) (ball L J) (dom L J) ∧ Convex ℝ (ball L J) ∧
  Bornology.IsBounded (ball L J) ∧ IsClosed (dom L J) ∧ Module.finrank ℝ (pp L J) = 2 * complexDimension L J ∧
  (∀ J' ∈ dom L J, ∃ Y ∈ pp L J, Aut L (NormedSpace.exp (ad L ℝ Y)) ∧ J' = NormedSpace.exp (ad L ℝ Y) *ᵥ J) ∧
  ∀ b ∈ ball L J, Aut L (ex2 L (xi L J b)) ∧ (∀ B, IsFrame L J J B → IsFrame L J (Phi L J b) (ex2 L (xi L J b) * of B)) ∧
    ∀ U, Sub L U → (∀ x ∈ U, br L ℝ J x ∈ U) → (Phi L J b - J ∈ U ↔ b ∈ U)
def DomainChartAgreement : Prop := ∀ D : LieLatticeDatum, ∀ y ∈ D.X, dom D.L y = D.X ∧ pp D.L y = D.pp y ∧ ∀ b ∈ ball D.L y,
  D.co y (Phi D.L y b) = xi D.L y b ∧ D.Tr (xi D.L y b) y (Phi D.L y b)
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
inductive Orb (ϖ : ι → ℤ) : (ι → ℤ) → Prop
  | z : Orb ϖ 0
  | s (m : ι → ℤ) (i : ι) : Orb ϖ m → Orb ϖ (m + Pi.single i ((ϖ - m ᵥ* A) i))
def Two (ϖ μ : ι → ℤ) : Prop := ∀ m m', Orb A ϖ m → Orb A ϖ m' → (m - m') ⬝ᵥ μ ≤ 1
end
variable {L}
variable (L)
end ShimuraZilberPink.Lie
