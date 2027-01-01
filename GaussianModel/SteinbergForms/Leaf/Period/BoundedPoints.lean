import GaussianModel.SteinbergForms.Leaf.Period.PluckerCoordinates

noncomputable section
namespace SteinbergForms.Leaf.Shtuka
open SteinbergRankThree.Datum (ℓ)
open Roots (log unity fn)
open Matrix Finset Filter Function
open scoped MatrixGroups NNReal Topology
variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {n : ℕ} [NeZero n] {S : Type} {𝒰 : Ultrafilter S}

structure Balanced (z : Shtuka K n) : Prop where
  le (i j) : (z.entry i j).height ≤ 1
  ge {v} : (∀ j, (z.site v j).height ≤ 1) → ‖v‖₊ ≤ 2

namespace Exchange
variable {z : S → Shtuka K n} {I : Finset (Fin n)} {h : Fin n → Both n}

def vol (z : S → Shtuka K n) (h : Fin n → Both n) (s : S) := ((z s).mix h).base
def swaps (z : S → Shtuka K n) (h : Fin n → Both n) (i : Fin n) : Both n →ₗ[ℚ_[ℓ]] S → Roots ℂ_[ℓ] := .pi fun s => (z s).swap h i
@[simp] theorem swaps_apply (i x s) : swaps z h i x s = (z s).swap h i x := rfl
variable (𝒰 z I h) in
structure Good : Prop where
  site : ∀ i ∈ I, (h i).2 = 0
  torsion : ∀ i ∉ I, (h i).1 = 0
  big : vol z h ∉ small 𝒰 ℂ_[ℓ]

variable (b : ∀ s, (z s).Balanced) (M : Maximal (∃ h, Good 𝒰 z · h) I)
include M

include b
end Exchange

theorem IsDual.site {z : Shtuka K n} {Q} (h : z.IsDual Q) (v) : z.base.leg (∑ j, fn (z.site v j) * Q j) = 0 := by
  have := Roots.leg_mulVec (v := z.mat *ᵥ Q) h.kills ((algebraMap ℚ_[ℓ] Curve).mapMatrix (of fun _ => v)) 0
  rwa [mulVec_mulVec, ← mat_smul] at this

end SteinbergForms.Leaf.Shtuka
