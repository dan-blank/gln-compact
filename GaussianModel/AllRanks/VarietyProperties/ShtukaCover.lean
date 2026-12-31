import GaussianModel.AllRanks.Variety.Shtukas

noncomputable section
namespace Grand.Variety
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology
open scoped Pointwise
variable {J K F F₀ E I : Type} [OpField K] [OpField F] [Consts K F] [OpField F₀] [Consts K F₀] [AddCommGroup E] {d : ℕ} {𝒰 : Ultrafilter I}

variable (K F₀) in
structure Adjoins [Consts F₀ F] (x : AddChar E F) : Prop where
  tower (a) : emb F₀ F (emb K F₀ a) = emb K F a
  free (S : Finset E) (a : E → F₀) (y : F) :
    .ofReal (∑ k ∈ S, ‖a k‖) ≤ Rk (Submodule.span F₀ᵐᵒᵖ ((fun k => x k * emb F₀ F (a k)) '' S)) (ideal F₀ y) + S.card * .ofReal ‖y‖

variable [Module ℚ E]

structure Pads.Covers (X : Pads K E) [Consts F₀ X.F] (𝒰 : Ultrafilter I) (u : E → I → F₀) : Prop where
  adjoins : Adjoins K F₀ X.x
  base : ∀ᶠ i in late, X.base i ⊆ range X.x * range (emb F₀ X.F)
  quot (φ) : Tendsto (fun i => {X.x (-φ) * emb F₀ X.F (u φ i)}) (𝒰 : Filter I) (X.sections 0)

variable [Countable I]

namespace Cover
open Volume (Counter Monos single)
open Toric (lin)
open scoped Volume
variable {𝓒 : Counter K F 𝒰} {𝓜 : Monos E 𝓒} {Y : Numbers E d} {H : Val E → ℝ} {c : Cover 𝓜 Y} (σ : c.Sizes)
local notation "ι" => emb F c.G

end Cover
end Grand.Variety

namespace Grand.Variety.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass _root_.Grand.Count Filter Topology
open QuaternionForms
open Volume (Exact IsUnits Sep counter ofMap)
open scoped Pointwise Volume
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {H : Count.Sizes k} {I E : Type} [Countable I] [AddCommGroup E] [Module ℚ E]
  {φ : Scaling k} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {u : E → I → InvertibleMatrixClass Ω} {d : ℕ} (U : IsUnits φ H 𝒰 u) (𝓢 : Stable φ H 𝒰 d)
  [HasPoints (Op k.lin) (Op Ω)] [Algebra ℚ (Op Ω)] (dim : 0 < d) (rays : H.HasRays)
  (cauchy : ∀ h ∈ H, ∀ ψ, h.matrixSizes.Agree (𝒰.toFilter ×ˢ 𝒰.toFilter) (u ψ ·.1) (u ψ ·.2))
local notation "K" => Op k.lin
include dim rays cauchy

end Grand.Variety.Cover
