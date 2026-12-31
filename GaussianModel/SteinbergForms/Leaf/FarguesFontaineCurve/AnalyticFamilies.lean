import GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve.LegAbsoluteValue

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Filter
open scoped NNReal Topology
open Roots (unity fn)
variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {S : Type}

structure Family (A : Subalgebra K (S → K)) (Y : Set S) (x : S → Roots ℂ_[ℓ]) : Prop where
  bdd : ∃ r < 1, ∀ s ∈ Y, ‖x s‖ ≤ r
  near (a) : ∀ ε > 0, ∃ g ∈ A, ∀ s ∈ Y, ‖toC (g s) - x s a‖ ≤ ε
def families (A : Subalgebra K (S → K)) (Y : Set S) : Subalgebra Curve (S → Curve) :=
  Algebra.adjoin _ ((fun x s => Roots.fn (x s)) '' {x | Family A Y x})

namespace Curve
variable {A : Subalgebra K (S → K)} {Y : Set S} {ρ r r' u : ℝ} {κ C : ℝ≥0}

variable (A Y) in
def limits : Subalgebra ℂ_[ℓ] (Y → ℂ_[ℓ]) where
  carrier := {f | (∃ C > 0, ∀ s, ‖f s‖₊ ≤ C) ∧ ∀ ε > 0, ∃ g ∈ A, ∀ s : Y, ‖toC (g s) - f s‖₊ ≤ ε}
  add_mem' := fun ⟨⟨C, c, x⟩, a⟩ ⟨⟨D, _, y⟩, b⟩ => ⟨⟨C + D, by positivity, fun s => (nnnorm_add_le ..).trans (add_le_add (x s) (y s))⟩, fun ε e => by
    obtain ⟨g, m, k⟩ := a ε e
    obtain ⟨h, n, l⟩ := b ε e
    exact ⟨_, add_mem m n, fun s => by simpa [add_sub_add_comm] using NormedField.valuation.map_add_le (k s) (l s)⟩⟩
  mul_mem' := fun {f f'} ⟨⟨C, c, x⟩, a⟩ ⟨⟨D, d, y⟩, b⟩ => ⟨⟨C * D, by positivity, fun s => nnnorm_mul_le_of_le (x s) (y s)⟩, fun ε e => by
    obtain ⟨g, m, k⟩ := a _ (div_pos e d)
    obtain ⟨h, n, l⟩ := b _ (lt_min d (div_pos e c))
    refine ⟨_, mul_mem m n, fun s => val_trans NormedField.valuation (f s * toC (h s)) ?_ ?_⟩
    · grw [Pi.mul_apply, map_mul, ← sub_mul, map_mul, val_le NormedField.valuation _ (le_min_iff.1 (l s)).1 (y s), NormedField.valuation_apply, k, div_mul_cancel₀ _ d.ne']
    · grw [Pi.mul_apply, ← mul_sub, NormedField.valuation_apply, nnnorm_mul, x, l, min_le_right, mul_div_cancel₀ _ c.ne']⟩
  algebraMap_mem' a := ⟨⟨‖a‖₊ + 1, by simp⟩, fun ε e =>
    have ⟨b, h⟩ := (InC.dense (K := K)).exists_dist_lt a (NNReal.coe_pos.2 e)
    ⟨_, A.algebraMap_mem b, fun _ => (dist_eq_norm' a _ ▸ h).le⟩⟩
variable (A Y) in
def good : AddSubmonoid (Y → Roots ℂ_[ℓ]) where
  carrier := {x | (∃ κ < 1, ∀ s, ‖x s‖₊ ≤ κ) ∧ ∀ c, (x · c) ∈ limits A Y}
  zero_mem' := ⟨⟨0, by simp⟩, fun _ => (limits A Y).one_mem⟩
  add_mem' := fun ⟨⟨_, k, x⟩, a⟩ ⟨⟨_, l, y⟩, b⟩ =>
    ⟨⟨_, max_lt k l, fun s => (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le_max (x s) (y s))⟩, fun c => (limits A Y).mul_mem (a c) (b c)⟩
theorem family_iff {x : S → Roots ℂ_[ℓ]} : Family A Y x ↔ (fun s : Y => x s) ∈ good A Y :=
  ⟨fun ⟨⟨r, l, b⟩, h⟩ => ⟨⟨r.toNNReal, by simpa, fun s => (b s s.2).trans r.le_coe_toNNReal⟩, fun c => ⟨⟨1, one_pos, fun _ => (Roots.norm_apply ..).le⟩,
    fun ε e => (h c ε e).imp fun _ h => ⟨h.1, fun s => h.2 s s.2⟩⟩⟩,
  fun ⟨⟨κ, l, b⟩, h⟩ => ⟨⟨κ, l, fun s m => b ⟨s, m⟩⟩, fun c ε e => ((h c).2 ⟨ε, e.le⟩ e).imp fun _ h => ⟨h.1, fun s m => h.2 ⟨s, m⟩⟩⟩⟩
variable {x : Y → Roots ℂ_[ℓ]}
end Curve

namespace Family
open SteinbergForms.Leaf.Curve
variable {A : Subalgebra K (S → K)} {Y : Set S} {x y : S → Roots ℂ_[ℓ]} {f : S → Curve}

theorem const (x : Roots ℂ_[ℓ]) : Family A Y fun _ => x := family_iff.2 ⟨⟨‖x‖₊, x.norm_lt_one, fun _ => le_rfl⟩, fun c => (limits A Y).algebraMap_mem (x c)⟩
end Family
end SteinbergForms.Leaf
