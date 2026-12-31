import GaussianModel.AllRanks.ModeratePlaces.Exceptional
import GaussianModel.AllRanks.Chain.Defs

noncomputable section
namespace Grand.Chain
open MeasureTheory Filter Topology 𝔸 Set
open Matrix hiding vec
variable {n : ℕ} {c : Chain n} {g : GL (Fin n) 𝔸}

theorem dwells_iff : c.Dwells g ↔
    c.z = 0 ∧ ∃ a b, a < b ∧ c.Atomic b ∧ (∀ v, g.1 *ᵥ rat v ∈ c.fwd.stab a) ∧ ∀ x ∈ c.fwd.stab b, ∃ v, g.1 *ᵥ rat v = x := by
  refine and_congr_right' ⟨fun ⟨_, _, l, h⟩ => ?_, fun ⟨a, b, l, B, lo, hi⟩ => ?_⟩
  · obtain ⟨a, p, l⟩ := exists_between l
    obtain ⟨b, k, q⟩ := exists_between l
    obtain ⟨A, e⟩ := h a ⟨p, l⟩
    obtain ⟨B, f⟩ := h b ⟨p.trans k, q⟩
    rw [c.group_of_mem A] at e
    rw [c.group_of_mem B] at f
    exact ⟨_, _, c.strictMonoOn_radius 1 A B k, c.atomic_radius B, fun v => e.ge ⟨v, rfl⟩, fun _ m => f.le m⟩
  have A := B.mono l.le
  exact ⟨_, _, (c.timed 1).mono A B l, fun t m => ⟨c.isLowerSet_times 1 m.2.le (B.time_mem 1), Subset.antisymm
    (fun x i => hi x ((B.group_time 1).le (c.group_mono 1 m.2.le i))) (range_subset_iff.2 fun v => c.group_mono 1 m.1.le ((A.group_time 1).ge (lo v)))⟩⟩

theorem Dwells.smul (d : c.Dwells g) (h : GL (Fin n) 𝔸) : (h • c).Dwells (h * g) := by
  obtain ⟨z, a, b, l, B, lo, hi⟩ := dwells_iff.1 d
  have k := c.carries_smul h
  simp only [dwells_iff, Units.val_mul, ← mulVec_mulVec, smul_z]
  refine ⟨z, a, b, l, k.atomic.2 B, fun v => k.mem_stab (lo v), fun x m => (hi _ (k.symm.mem_stab m)).imp fun v e => ?_⟩
  rw [e, mulVec_mulVec, h.mul_inv, one_mulVec]

namespace Blocks
variable (g)

end Grand.Chain.Blocks
