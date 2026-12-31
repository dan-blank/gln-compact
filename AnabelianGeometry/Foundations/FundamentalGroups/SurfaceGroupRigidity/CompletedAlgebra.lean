import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.FactorFibres
import AnabelianGeometry.Foundations.FundamentalGroups.OuterAction.CoefficientRings
import AnabelianGeometry.Foundations.FundamentalGroups.OuterActions.SkewTerms

noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal FrattiniFrame Matrix

variable {l g : ℕ} [Fact l.Prime] {A : Type} [Ring A] [Algebra (Kb l) A]
def wd (x : J g → A) (w : List (J g)) : A := (w.map x).prod
structure CompletedSurfaceGroupAlgebra (l : ℕ) [Fact l.Prime] (g : ℕ) (A : Type) [Ring A] [Algebra (Kb l) A] where
  u : J g → Aˣ
  Fi : ℕ → Submodule (Kb l) A
  rel : FreeGroup.lift u (surfaceWord g) = 1
  top : Fi 0 = ⊤
  mul : ∀ (m n : ℕ), ∀ a ∈ Fi m, ∀ b ∈ Fi n, a * b ∈ Fi (m + n)
  sp : ∀ n : ℕ, Fi n = Submodule.span (Kb l) {y | ∃ w : List (J g), w.length = n ∧ y = wd (fun i => (u i : A) - 1) w} ⊔ Fi (n + 1)
  existsUniqueLimit : ∀ z : ℕ → A, (∀ n, z n ∈ Fi n) → ∃! a : A, ∀ n, a - ∑ k ∈ Finset.range n, z k ∈ Fi n
  ind : ∀ (n : ℕ) (i : Fin g), LinearIndependent (Kb l) fun w : {w : List (J g) // w.length = n ∧ AvoidsGeneratorPairInfix i w} =>
    (Fi (n + 1)).mkQ (wd (fun j => (u j : A) - 1) w.1)
def CompletedSurfaceGroupAlgebra.xi (U : CompletedSurfaceGroupAlgebra l g A) (i : J g) : A := (U.u i : A) - 1
def PadicIntAdjoin₂ (z : Kb l) : Subring (Kb l) := (Algebra.adjoin ℤ_[l] {z}).toSubring
variable {F : Type} [Group F] [TopologicalSpace F]
end OuterAction₂
end G
end PadicSections
