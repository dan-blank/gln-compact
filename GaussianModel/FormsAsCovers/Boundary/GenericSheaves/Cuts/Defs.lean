import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Defs

noncomputable section

namespace FormsAsCovers.Boundary.Long.Ground

open FormsAsCovers.Tests Filter

variable {P : Type} {ι : Type*} (W : Ground P) {u v : P → ℝ}

def Slight (u : P → ℝ) : Prop := ∀ᶠ m in atTop, |u| ≤ W.z m

theorem slight_iff : W.Slight u ↔ ∃ m, |u| ≤ W.z m := ⟨Eventually.exists, fun ⟨m, h⟩ => (eventually_ge_atTop m).mono fun _ l => h.trans (W.mono l)⟩

variable {W} in
theorem Slight.add (h : W.Slight u) (k : W.Slight v) : W.Slight (u + v) :=
  have ⟨m, a, b⟩ := (h.and k).exists
  W.slight_iff.2 ⟨m + 1, fun p => (abs_add_le (u p) (v p)).trans ((add_le_add (a p) (b p)).trans (W.grows m p))⟩

def slight : Submodule ℝ (P → ℝ) where
  carrier := {u | W.Slight u}
  zero_mem' := .of_forall (by simpa using W.nonneg)
  add_mem' := Slight.add
  smul_mem' c u h := by
    have (n : ℕ) : W.Slight ((n + 1) • u) := n.rec (by simpa) fun n ih => by rw [succ_nsmul]; exact ih.add h
    refine (this ⌈|c|⌉₊).mono fun m l p => le_trans ?_ (l p)
    simp only [Pi.abs_apply, Pi.smul_apply, smul_eq_mul, abs_mul, nsmul_eq_mul (α := ℝ), Nat.abs_cast]
    gcongr; exact (Nat.le_ceil _).trans (by simp)

def cone (N : PointedCone ℝ (P → ℝ)) : PointedCone ℝ (P → ℝ) where
  carrier := {u | ∃ v ∈ N, u - v ∈ W.slight}
  zero_mem' := ⟨0, zero_mem _, by simp⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, add_mem a c, by rw [add_sub_add_comm]; exact add_mem b d⟩
  smul_mem' c _ := fun ⟨_, a, b⟩ => ⟨_, Submodule.smul_mem N c a, by rw [← smul_sub]; exact W.slight.smul_mem c.1 b⟩

def space (Y : Space P) : Space P where
  Convex := W.cone Y.Convex
  sup_mem := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, Y.sup_mem a c, (Eventually.and b d).mono fun _ h p => (abs_max_sub_max_le_max ..).trans (max_le (h.1 p) (h.2 p))⟩

variable (T : ι → Sheaves P)

end FormsAsCovers.Boundary.Long.Ground
