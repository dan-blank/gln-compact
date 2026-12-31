import AbelianVarieties.MumfordTate.TateForms.Topology.UniversalCover.Defs

open Matrix Filter Topology MvPolynomial MeasureTheory Complex Laplacian
noncomputable section
namespace MumfordTateTateForms.AE
open MumfordTateTateForms.V (UniversalCover₂)
abbrev U {σ : Type} (s : MvPolynomial σ ℤ) := {y : σ → ℂ // aeval y s ≠ 0}
def o {Z : Type} [TopologicalSpace Z] (x : Z) : UniversalCover₂ x := ⟨x, .mk (.refl x)⟩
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
end MumfordTateTateForms.AE
