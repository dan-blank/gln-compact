import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Annulus
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TateBall
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Defs
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Chars
open Laurent
open P (padicLogarithm)
variable {p : ℕ} [hp : Fact p.Prime] {ι σ G C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [NormedField C]
  [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] {f a : Chars G C → C}
  {U : Set (Chars G C)} {r : ℝ}

namespace IrrationalWeightDivisor

variable (C) in
structure Exp where
  e : Chars (Multiplicative C) C
  spec : ∀ᶠ y in 𝓝 0, padicLogarithm (e (.ofAdd y) : C) = y

variable (p C) in
include hp in
theorem nonempty_exp : Nonempty (Exp C) := by
  have : IsUltrametricDist (Multiplicative C) := ‹IsUltrametricDist C›
  let S := IsUltrametricDist.ball_openSubgroup (Multiplicative C) (Pow.inv_p_pos p)
  obtain ⟨χ, h⟩ := exists_char_padicLog_eq_of_norm_lt p (G := S.toSubgroup) (l := fun g => g.1.toAdd) (continuous_toAdd.comp continuous_subtype_val)
    (fun _ _ => rfl) fun g => (mem_ball_zero_iff (a := g.1.toAdd)).1 g.2
  obtain ⟨e, rfl⟩ := exists_extend_of_isOpenMap (φ := ⟨S.toSubgroup.subtype, continuous_subtype_val⟩) S.isOpen.isOpenMap_subtype_val χ
    fun g h => by rw [show g = 1 from Subtype.ext h, map_one]
  exact ⟨e, eventually_of_mem (Metric.ball_mem_nhds _ (Pow.inv_p_pos p)) fun y k => (h ⟨.ofAdd y, k⟩).2⟩

variable (e : Exp C) (l : G →ₜ* Multiplicative ℚ_[p])

def Exp.path (t : C) : Chars G C := e.e.comp ⟨.mk' (fun g => .ofAdd (t * algebraMap ℚ_[p] C (l g).toAdd)) fun _ _ => by simp [mul_add],
  continuous_ofAdd.comp (continuous_const.mul ((continuous_algebraMap ℚ_[p] C).comp (continuous_toAdd.comp l.continuous)))⟩

theorem Exp.path_apply (t : C) (g : G) : e.path l t g = e.e (.ofAdd (t * algebraMap ℚ_[p] C (l g).toAdd)) := rfl

theorem Exp.near (h : 0 < r) : ∀ᶠ y : C in 𝓝 0, ‖(e.e (.ofAdd y) : C) - 1‖ < r :=
  (((continuous_val e.e).comp continuous_ofAdd).tendsto' 0 1 (by simp)).eventually (eventually_norm_sub_lt 1 h)

theorem mul_small {P : C → Prop} (h : ∀ᶠ y in 𝓝 0, P y) (B : ℝ) : ∀ᶠ t in 𝓝 0, ∀ x, ‖x‖ ≤ B → P (x * t) := by
  obtain ⟨ε, hε, h⟩ := NormedAddGroup.nhds_zero_basis_norm_lt.eventually_iff.1 h
  obtain ⟨d, d0, hd⟩ := exists_pos_mul_lt hε B
  exact NormedAddGroup.nhds_zero_basis_norm_lt.eventually_iff.2 ⟨d, d0, fun t ht x hx => h ((norm_mul_le_of_le hx (le_of_lt ht)).trans_lt hd)⟩

variable (C) in
theorem cont : Continuous fun g => algebraMap ℚ_[p] C (l g).toAdd := (continuous_algebraMap ℚ_[p] C).comp (continuous_toAdd.comp l.continuous)

theorem all_small {P : C → Prop} (h : ∀ᶠ y in 𝓝 0, P y) : ∀ᶠ t in 𝓝 0, ∀ g, P (t * algebraMap ℚ_[p] C (l g).toAdd) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (cont C l).continuousOn
  exact (mul_small h B).mono fun t h g => mul_comm _ t ▸ h _ (hB g trivial)

theorem Exp.tendsto : Tendsto (e.path l) (𝓝 0) (tiny G C) :=
  tiny_basis.tendsto_right_iff.2 fun _ h => (all_small l (e.near h)).mono fun _ h g _ => (h g).le

include hp
variable {s : Chars G C → Chars G C} {θ : Chars G C}

variable [IsMulTorsionFree G]

end IrrationalWeightDivisor

include hp
variable [IsMulTorsionFree G]

end ArtinSoluble.L.Chars
