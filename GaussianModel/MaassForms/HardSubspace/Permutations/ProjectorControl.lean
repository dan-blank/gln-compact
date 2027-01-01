import GaussianModel.Foundations.Sites.SortedChain

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open GaussianFoundations Finset
variable {Λ G I : Type*} [Lattice Λ] [BoundedOrder Λ] [CommGroup G] (ρ : G →* Λ ≃o Λ) (T : ℕ)

theorem iso_sorted (g : Λ ≃o Λ) (F j r) : g (sorted F j r) = sorted (fun t => g (F t)) j r :=
  map_sorted g g.map_top g.map_bot g.map_sup g.map_inf ..

theorem sorted_shift {F F' : ℕ → Λ} (h : ∀ t, F' (t + 1) ≤ F t) : ∀ j r, sorted F' (j + 1) (r + 1) ≤ sorted F j r
  | _, 0 => by simp
  | 0, r + 1 => by simp [sorted_succ]
  | j + 1, r + 1 => by
    rw [sorted_succ, sorted_succ F]; exact sup_le_sup (sorted_shift h j _) (inf_le_inf (sorted_shift h j r) (h j))

variable [RankLattice Λ]

def total (F F' : ℕ → Λ) : ℝ := ∑ t ∈ range T, dist (F t) (F' t)

def energy (F : ℕ → Λ) : ℝ := ∑ t ∈ range T, t * rk (F t)

@[simp] theorem total_self (F : ℕ → Λ) : total T F F = 0 := by simp [total]
theorem total_comm (F F' : ℕ → Λ) : total T F F' = total T F' F := by simp only [total, dist_comm]

theorem total_triangle (F F' F'' : ℕ → Λ) : total T F F'' ≤ total T F F' + total T F' F'' := by
  simp only [total, ← sum_add_distrib]; exact sum_le_sum fun _ _ => dist_triangle ..

theorem total_sorted_le (F : ℕ → Λ) :
    total T F (fun t => sorted F T (t + 1)) ≤ 2 * (energy T F - energy T fun t => sorted F T (t + 1)) := by
  induction T with
  | zero => simp [total, energy]
  | succ T ih =>
    have m t : sorted F T (t + 1) ≤ sorted F (T + 1) (t + 1) := sorted_monotone F _ T.le_succ
    have l : sorted F (T + 1) (T + 1) ≤ F T := by simp [sorted_succ, sorted_eq_bot]
    have a := total_triangle T F (fun t => sorted F T (t + 1)) fun t => sorted F (T + 1) (t + 1)
    have b : 0 ≤ ∑ t ∈ range T, (T - (t + 1) : ℝ) * (rk (sorted F (T + 1) (t + 1)) - rk (sorted F T (t + 1))) :=
      sum_nonneg fun t h => mul_nonneg (sub_nonneg.2 (mod_cast mem_range.1 h)) (sub_nonneg.2 (rk_mono (m t)))
    have c := sum_rk_sorted F (T + 1)
    simp only [total, energy, sum_range_succ, dist_of_le (m _), sub_mul, mul_sub, add_mul, one_mul, sum_sub_distrib, sum_add_distrib,
      ← mul_sum, sum_rk_sorted] at *
    rw [dist_comm (F T), dist_of_le l]; nlinarith

def Steps (g : G) (F : ℕ → Λ) : Prop := ∀ t, ρ g (F (t + 1)) ≤ F t

structure ControlsAutomorphisms (H : Set G) (O : (ℕ → Λ) → ℕ → Λ) : Prop where
  steps (F) : ∀ g ∈ H, Steps ρ g (O F)
  keeps {g F} : Steps ρ g F → Steps ρ g (O F)
  closed (p : Λ → Prop) : p ⊤ → p ⊥ → (∀ {a b}, p a → p b → p (a ⊔ b)) → (∀ {a b}, p a → p b → p (a ⊓ b)) →
    (∀ g {a}, p a → p (ρ g a)) → ∀ {F}, (∀ t, p (F t)) → ∀ t, p (O F t)
  contract (F F') : total T (O F) (O F') ≤ total T F F'
  cost (F) : total T F (O F) ≤ 2 * (energy T F - energy T (O F))
  idle (F) {B} : (∀ g ∈ H, ρ g B = B) → total T (O F) (fun _ => B) ≤ total T F fun _ => B

theorem controlsAutomorphisms_id : ControlsAutomorphisms ρ T ∅ id :=
  ⟨by simp, id, fun _ _ _ _ _ _ _ h => h, fun _ _ => le_rfl, by simp, fun _ _ _ => le_rfl⟩

variable {ρ T} in
theorem ControlsAutomorphisms.comp {H H' O O'} (h : ControlsAutomorphisms ρ T H O) (k : ControlsAutomorphisms ρ T H' O') : ControlsAutomorphisms ρ T (H ∪ H') fun F => O (O' F) where
  steps F g m := m.elim (h.steps _ g) fun m => h.keeps (k.steps F g m)
  keeps m := h.keeps (k.keeps m)
  closed p a b c d e _ m := h.closed p a b c d e (k.closed p a b c d e m)
  contract _ _ := (h.contract ..).trans (k.contract ..)
  cost F := by linarith [h.cost (O' F), k.cost F, total_triangle T F (O' F) (O (O' F))]
  idle F _ m := (h.idle _ fun g n => m g (.inl n)).trans (k.idle F fun g n => m g (.inr n))

variable (hρ : ∀ g X, rk (ρ g X) = rk X)
include hρ

end Maass.HardSubspace₂.Permutations
