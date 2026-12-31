import GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.TestFunctions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

noncomputable section
namespace SteinbergForms.Actual.Linear
open NumberField GaussianFoundations.Ideles Filter Topology Analysis.Standard
open MeasureTheory hiding integral
open scoped Classical

theorem eventually_large {P : ℂ → Prop} {σ : ℝ} (h : ∀ s : ℂ, σ < s.re → P s) : ∀ᶠ s in 𝓝 (σ + 1 : ℂ), P s :=
  eventually_of_mem ((GaussianFoundations.HeckeCharacters₂.isOpen_re σ).mem_nhds (by simp)) h

theorem eq_of_large {a b : ℂ → ℂ} (p : Differentiable ℂ a) (q : Differentiable ℂ b) {σ : ℝ} (h : ∀ s : ℂ, σ < s.re → a s = b s) (s) : a s = b s :=
  congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => p.analyticAt z) (fun z _ => q.analyticAt z) (eventually_large h)) s

variable [Rank] {S : Finset (Place F)} {α : Place F → Fin n → ℂ} {φ : AdelicMatricesˣ → ℂ} {Φ : AdelicMatrices → ℂ} {v : Place F} {X : Type} {T : Finset X}

variable (h : IsForm S α φ) {x : AdelicMatricesˣ} (ne : φ x ≠ 0) (large : ∀ v ∉ S, ‖ev v (Automorphic.Tate.different F).1‖ = 1) (out : v ∉ S)
include h ne large out

end SteinbergForms.Actual.Linear
