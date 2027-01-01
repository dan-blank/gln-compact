import GaussianModel.SteinbergForms.Leaf.Period.TwoPeriods

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Roots (log unity fn)
open Matrix Finset Filter Function
open scoped NNReal Topology
variable {S : Type} {𝒰 : Ultrafilter S}

def Null (𝒰 : Ultrafilter S) (f : S → ℝ≥0) : Prop := Tendsto f 𝒰 (𝓝 0)
variable {f g : S → ℝ≥0}
theorem null_iff : Null 𝒰 f ↔ ∀ ε > 0, ∀ᶠ s in 𝒰, f s < ε := NNReal.nhds_zero_basis.tendsto_right_iff
theorem not_null : ¬Null 𝒰 f ↔ ∃ c > 0, ∀ᶠ s in 𝒰, c ≤ f s := by simp [null_iff]
namespace Null
theorem zero : Null 𝒰 fun _ => 0 := tendsto_const_nhds
theorem mono' (h : Null 𝒰 f) (l : ∀ᶠ s in 𝒰, g s ≤ f s) : Null 𝒰 g := tendsto_nhds_bot_mono h l
theorem mono (h : Null 𝒰 f) (l : ∀ s, g s ≤ f s) : Null 𝒰 g := h.mono' (.of_forall l)
theorem const_mul (h : Null 𝒰 f) (c) : Null 𝒰 (c * f ·) := by simpa [Null] using Tendsto.const_mul c h
theorem mul (h : Null 𝒰 f) (b : ∃ C, ∀ᶠ s in 𝒰, g s ≤ C) : Null 𝒰 fun s => f s * g s :=
  let ⟨C, b⟩ := b; (h.const_mul C).mono' (b.mono fun s b => by grw [b, mul_comm])
theorem max (h : Null 𝒰 f) (k : Null 𝒰 g) : Null 𝒰 fun s => max (f s) (g s) := by simpa [Null] using Tendsto.max h k
end Null

variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {n : ℕ}

variable (K 𝒰) in
def small : Submodule ℚ_[ℓ] (S → Roots K) where
  carrier := {x | Null 𝒰 fun s => (x s).height}
  zero_mem' := by simpa using Null.zero
  add_mem' a b := (a.max b).mono fun _ => Roots.height_add_le le_sup_left le_sup_right
  smul_mem' c _ a := (a.const_mul _).mono fun _ => (Roots.height_smul c).le

def Bdd (x : S → Roots K) : Prop := ∃ C, ∀ s, (x s).height ≤ C

variable (𝒰) in
structure Tame (y : S → Roots ℂ_[ℓ]) : Prop where
  bdd : Bdd y
  big : y ∉ small 𝒰 ℂ_[ℓ]

namespace Tame
variable {x y : S → Roots ℂ_[ℓ]} (h : Tame 𝒰 y)
include h

theorem ne : ∀ᶠ s in 𝒰, y s ≠ 0 := let ⟨_, p, k⟩ := not_null.1 h.big; k.mono fun _ k => Roots.height_eq_zero.not.1 (p.trans_le k).ne'

end Tame

namespace Shtuka
variable (z : Shtuka K n)

variable (n) in
abbrev Both := (Fin n → ℚ_[ℓ]) × (Fin n → ℚ_[ℓ])

def row : Both n →ₗ[ℚ_[ℓ]] Fin n → Roots K := z.site.coprod ((LinearMap.toSpanSingleton ℚ_[ℓ] (Roots K) unity).compLeft _)
theorem row_apply (x j) : z.row x j = z.site x.1 j + x.2 j • unity := rfl

theorem log_row [NeZero n] (x) : ∃ α, ∀ j, log (z.row x j) = α * z.period j := by
  obtain ⟨-, -, α, h⟩ := z.period_spec
  exact ⟨∑ i, x.1 i • α i, fun j => by simp only [Shtuka.log] at h; simp [row_apply, site_apply, h, sum_mul]⟩

variable [NeZero n] (h : Fin n → Both n)
def mix : Shtuka K n := ⟨fun i => z.row (h i), fun i i' j j' => by choose α e using z.log_row; simp only [e]; ring⟩

theorem mat_mix_update [DecidableEq (Fin n)] (i x) : (z.mix (update h i x)).mat = (z.mix h).mat.updateRow i fun j => fn (z.row x j) := by
  ext k j; obtain rfl | e := eq_or_ne k i <;> simp [mat, mix, *]

theorem base_mix (i x) : elementT ^ (n - 1) * fn (z.mix (update h i x)).base = ∑ j, fn (z.row x j) * (z.mix h).mat.adjugate j i := by
  rw [← det_eq, mat_mix_update, ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]; rfl

def swap (i : Fin n) : Both n →ₗ[ℚ_[ℓ]] Roots ℂ_[ℓ] where
  toFun x := (z.mix (update h i x)).base
  map_add' x y := Roots.fn_injective <| mul_left_cancel₀ (pow_ne_zero (n - 1) elementT_ne_zero) <| by simp [mul_add, base_mix, add_mul, sum_add_distrib]
  map_smul' c x := Roots.fn_injective <| mul_left_cancel₀ (pow_ne_zero (n - 1) elementT_ne_zero) <| by simp [base_mix, smul_sum]
@[simp] theorem swap_self (i) : z.swap h i (h i) = (z.mix h).base := by simp [swap]
end Shtuka
end SteinbergForms.Leaf
