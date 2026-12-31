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

theorem Good.update (g : Good 𝒰 z I h) {i v} (k : swaps z h i (v, 0) ∉ small 𝒰 ℂ_[ℓ]) : Good 𝒰 z (insert i I) (update h i (v, 0)) :=
  ⟨fun j _ => by have := g.site j; grind, fun j _ => by have := g.torsion j; grind, k⟩

theorem Good.second (g : Good 𝒰 z I h) {y} (t : Tame 𝒰 y) (f : ∀ s, log (y s) ≠ 0) {Q : S → Fin n → Curve}
    (q : ∀ s j, (y s).leg (Q s j) ≤ 1) (k : ∀ s v, (y s).leg (∑ j, fn ((z s).site v j) * Q s j) = 0) {u : Fin n → ℚ_[ℓ]}
    (A : ∀ i ∉ I, swaps z h i (0, u) ∈ small 𝒰 ℂ_[ℓ]) : Null 𝒰 fun s => (y s).leg (fn (vol z h s)) * (y s).leg (∑ j, u j • Q s j) := by
  have R (s x) : ∑ j, fn ((z s).row x j) * Q s j = ∑ j, fn ((z s).site x.1 j) * Q s j + elementT * ∑ j, x.2 j • Q s j := by
    simp [row_apply, add_mul, sum_add_distrib, Roots.fn_unity, mul_sum]
  have N (i j) : (h i).2 j • swaps z h i (0, u) ∈ small 𝒰 ℂ_[ℓ] := by
    by_cases m : i ∈ I; exacts [by simp [g.site i m], Submodule.smul_mem _ _ (A i m)]
  have N (i j) := (t.leg_null (N i j)).mul ⟨1, .of_forall (q · j)⟩
  simp only [← Valuation.map_mul] at N
  refine (Null.sum (t := univ) fun i => .sum (t := univ) (N i)).mono fun s => (mul_left_cancel₀ (Roots.leg_tElement_ne_zero (f s)) ?_).le
  have e : fn (vol z h s) * ∑ j, fn ((z s).row (0, u) j) * Q s j = ∑ i, fn ((z s).swap h i (0, u)) * ∑ j, fn ((z s).row (h i) j) * Q s j := by
    simp only [mul_sum, ← mul_assoc, vol, (z s).cramer_swap h (0, u), sum_mul]; exact sum_comm
  simp only [R, map_zero, Pi.zero_apply, zero_mul, sum_const_zero, zero_add, mul_add, sum_add_distrib, mul_left_comm _ elementT] at e
  simp only [← Valuation.map_mul]
  rw [e, add_comm, Valuation.map_add_supp _ _ (Ideal.sum_mem _ fun i _ => by rw [Valuation.mem_supp_iff, map_mul, k, mul_zero])]
  simp only [mul_sum, Pi.smul_apply, swaps_apply, map_smul, smul_mul_assoc, mul_smul_comm]

variable (b : ∀ s, (z s).Balanced) (M : Maximal (∃ h, Good 𝒰 z · h) I)
include M

theorem Good.small (g : Good 𝒰 z I h) {i} (m : i ∉ I) (v) : swaps z h i (v, 0) ∈ small 𝒰 ℂ_[ℓ] :=
  by_contra fun k => m (M.2 ⟨_, g.update k⟩ (subset_insert ..) (mem_insert_self ..))

include b
end Exchange

theorem IsDual.site {z : Shtuka K n} {Q} (h : z.IsDual Q) (v) : z.base.leg (∑ j, fn (z.site v j) * Q j) = 0 := by
  have := Roots.leg_mulVec (v := z.mat *ᵥ Q) h.kills ((algebraMap ℚ_[ℓ] Curve).mapMatrix (of fun _ => v)) 0
  rwa [mulVec_mulVec, ← mat_smul] at this

end SteinbergForms.Leaf.Shtuka
