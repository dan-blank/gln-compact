import GaussianModel.Varieties.Statement.WeilCohomology
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.RingHom.Smooth

noncomputable section
namespace Arakelov.Statement
open MvPolynomial Filter Topology GaussianVarieties GaussianVarieties.Statement NumberField
open scoped Classical ContDiff

section
variable {σ ι A : Type} (b : σ → ι) [CommRing A] {k : Type} [Field k]

abbrev forms (A : Type) [CommRing A] (a : ι → ℤ) := weightedHomogeneousSubmodule A (fun s => Pi.single (b s) 1) a

def zeros (k : Type) [Field k] [Algebra A k] (S : Set (MvPolynomial σ A)) : Set (σ → k) :=
  {v | (∀ i, ∃ s, b s = i ∧ v s ≠ 0) ∧ ∀ f ∈ S, aeval v f = 0}

variable [Algebra A k]

def value {m n : ℕ} {a} (M : Matrix (Fin n) (Fin m) (forms b A a)) (v : σ → k) := (M.map (aeval v ·.1)).mulVecLin

variable (A)

variable [Fintype ι]

end

structure Model (X : Factor) where
  {ι : Type}
  [fintype : Fintype ι]
  target : ι → Factor
  map (i) : Morphism X (target i)
  embeds : ∃ (i : ι) (g : Morphism (target i) X), ∀ x, g (map i x) = x
  norm (i) : Seminorm ℂ ((target i).Var → ℂ)
  smooth (i) : ContDiffOn ℝ ∞ (norm i) {0}ᶜ
  norm_star (i v) : norm i (star v) = norm i v
  lt_norm (i v) : v ≠ 0 → ‖v‖ < norm i v

attribute [instance] Model.fintype

namespace Model
variable {X : Factor} (𝒳 : Model X)

abbrev Var := Σ i, (𝒳.target i).Var

def ideal : Ideal (MvPolynomial 𝒳.Var ℤ) := ⨅ (x) (t : 𝒳.ι → Qbar), RingHom.ker (aeval fun s : 𝒳.Var => t s.1 * (𝒳.map s.1 x).1.rep s.2)

def points (k : Type) [Field k] : Set (𝒳.Var → k) := zeros Sigma.fst k (𝒳.ideal : Set (MvPolynomial 𝒳.Var ℤ))

def weight (a : 𝒳.ι → ℤ) (v : 𝒳.Var → ℂ) : ℝ := ∑ i, a i * Real.log (𝒳.norm i (v ⟨i, ·⟩))

def small (a : 𝒳.ι → ℤ) : Set (MvPolynomial 𝒳.Var ℤ ⧸ 𝒳.ideal) :=
  Ideal.Quotient.mk _ '' {f ∈ forms Sigma.fst ℤ a | ∀ v ∈ 𝒳.points ℂ, ‖aeval v f‖ ≤ Real.exp (𝒳.weight a v)}

end Model
end Arakelov.Statement
