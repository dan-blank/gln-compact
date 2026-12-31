import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.LagrangeInterpolation
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.Taylor
import GaussianModel.FormsAsCovers.FormsAtInfinity.Patch.VanishingHessians
import GaussianModel.FormsAsCovers.NearClass.Archimedean.BaseFunctions

namespace FormsAsCovers.Infinity.True.Single

open Finset Complex Near.Arch FormsAsCovers.Infinity.Norm
open Newton (tw)
open Thom (dyCovector)
open scoped ContDiff ComplexConjugate

noncomputable section

variable {n : ℕ} {x : Point n} {ι : Type} [Fintype ι] {δ B C : ℝ} {node : ι → ℝ} {κ : ι → ℝ → ℝ} {S : Set (Idx n → ℂ)}

def slopes (x : Point n) (v : ExteriorFockSpace (Idx n)) (a : Bool → ExteriorFockSpace (Idx n)) (c : ExteriorFockSpace (Idx n)) : Jet n := letI w := detAt x ^ 4
  (v, by₁ (dyCovector true x) ((4 * conj w) • a true), by₁ (dyCovector false x) ((-4 * w) • a false), by₁ (dyCovector true x) (by₁ (dyCovector false x) ((-16 * (w * conj w)) • c)))

def IsStencil.bump (h : IsStencil δ B node κ) (i : ι × ι) : Fn n := ⟨fun x => gridWeight κ 0 0 i (detAt x ^ 4),
  ((h.smooth _).comp (reCLM.contDiff.comp (Newton.contDiff_detAt.pow 4))).mul ((h.smooth _).comp (imCLM.contDiff.comp (Newton.contDiff_detAt.pow 4))), fun _ _ _ _ => rfl⟩

end

end FormsAsCovers.Infinity.True.Single
