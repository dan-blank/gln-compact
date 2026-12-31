import AbelianVarieties.MumfordTate.TateForms.Topology.UniversalCover.Defs

open Matrix Filter Topology MvPolynomial MeasureTheory Complex Laplacian
noncomputable section
namespace MumfordTateTateForms.AE
open MumfordTateTateForms.V (UniversalCover₂)
abbrev U {σ : Type} (s : MvPolynomial σ ℤ) := {y : σ → ℂ // aeval y s ≠ 0}
def o {Z : Type} [TopologicalSpace Z] (x : Z) : UniversalCover₂ x := ⟨x, .mk (.refl x)⟩
def Sz {σ : Type} (P : MvPolynomial σ ℤ) (T : ℝ) : Prop := (P.totalDegree : ℝ) ≤ T ∧ ∀ m, |(P.coeff m : ℝ)| ≤ Real.exp T
def Free {σ : Type} (x : σ → ℂ) (T r : ℝ) : Prop := ∀ P : MvPolynomial σ ℤ, P ≠ 0 → Sz P T → Real.exp (-r) ≤ ‖aeval x P‖
def Hol {σ : Type} [Fintype σ] {s : MvPolynomial σ ℤ} {x : U s} (f : UniversalCover₂ x → ℂ) : Prop :=
  ∀ y : UniversalCover₂ x, ∃ g : (σ → ℂ) → ℂ, AnalyticAt ℂ g y.1.1 ∧ ∀ᶠ y' in 𝓝 y, f y' = g y'.1.1
structure Pv (n t : ℕ) where
  s : MvPolynomial (Fin n) ℤ
  x : U s
  ρ : FundamentalGroup (U s) x →* GL (Fin t) ℤ
  Q : Matrix (Fin t) (Fin t) ℤ
  Q_symm : Qᵀ = Q
  Q_inv : ∀ g, (ρ g).1ᵀ * Q * (ρ g).1 = Q
  h : Fin t → ℤ
  π : UniversalCover₂ x → ℤ → Matrix (Fin t) (Fin t) ℂ
  π_mul : ∀ y i j, π y i * π y j = if i = j then π y i else 0
  π_sum : ∀ y, ∑ j ∈ Finset.univ.image h, π y j = 1
  π_conj : ∀ y j, (π y j).map star = π y (-j)
  π_Q : ∀ y j, (π y j)ᵀ * Q.map (↑) = Q.map (↑) * π y (-j)
  pos : ∀ y j (a : Fin t → ℂ), π y j *ᵥ a = a → a ≠ 0 → 0 < ((-1 : ℂ) ^ j * (a ⬝ᵥ Q.map (↑) *ᵥ star a)).re
  mon : ∀ g y j, π (g • y) j * (ρ g).1.map (↑) = (ρ g).1.map (↑) * π y j
  frame : ∀ y : UniversalCover₂ x, ∃ g : (Fin n → ℂ) → Matrix (Fin t) (Fin t) ℂ, (∀ a b, AnalyticAt ℂ (g · a b) y.1.1) ∧ ∀ᶠ y' in 𝓝 y, IsUnit (g y'.1.1) ∧
    (∀ j b, j < h b → π y' j *ᵥ (g y'.1.1 · b) = 0) ∧ (∀ j, (π y' j).rank = Fintype.card {b // h b = j}) ∧
    ∀ j b v, j + 1 < h b → π y' j *ᵥ (fun a => fderiv ℂ (g · a b) y'.1.1 v) = 0
namespace Pv
variable {n t : ℕ} (V : Pv n t)
def nj (y : UniversalCover₂ V.x) (a : Fin t → ℝ) (j : ℤ) : ℝ := ((-1 : ℂ) ^ j * ((V.π y j *ᵥ fun i => (a i : ℂ)) ⬝ᵥ V.Q.map (↑) *ᵥ fun i => (a i : ℂ))).re
def ψ (ε : ℝ) (a : Fin t → ℝ) (y : UniversalCover₂ V.x) : ℝ := Real.log ((1 + ε) * ∑ j ∈ Finset.univ.image V.h, V.nj y a j - ε * V.nj y a 0)
def co (y : UniversalCover₂ V.x) : Option (Fin n) → ℂ := fun i => i.elim (aeval y.1.1 V.s)⁻¹ y.1.1
end Pv
def Tr {d : ℕ} (W : Set (Fin d → ℂ)) (φ : (Fin d → ℂ) → ℂ) : Prop := IsOpen W ∧ IsConnected W ∧ DifferentiableOn ℂ φ W ∧
  ∀ P : MvPolynomial (Option (Fin d)) ℤ, P ≠ 0 → ∃ u ∈ W, aeval (fun i : Option (Fin d) => i.elim (φ u) u) P ≠ 0
def Good {d : ℕ} (u : Fin d → ℂ) (z : ℂ) : Prop := (∃ c : ℕ, ∀ᶠ T : ℕ in atTop, Free u T (T ^ c)) ∧
  ∀ a b : ℕ, 0 < a → (d * (d + 2) + 5) * a ≤ b → ∃ᶠ T : ℕ in atTop, Free (fun i : Option (Fin d) => i.elim z u) (T ^ a) (T ^ b)
end MumfordTateTateForms.AE
