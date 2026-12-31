import GaussianModel.Foundations.Laurent.Dirichlet.Defs

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet.AnalyticTower
open Set Function Filter Topology Metric

variable {F F' : Type} [OpField F] [OpField F'] {φ : F →ₒ F'} {G : Type} [Group G] [MetricSpace G] {j : Irrep G → ℂ} (T : Tower j)
  {d i l : ℕ} {s : ℕ → ℝ × G} {p : ℕ → Point φ} {δ ε y y' : ℝ} {u : (ℕ → ℝ × G) → ℝ}

def depth (δ y : ℝ) : ℕ := ⌊y / δ⌋₊ + 1

theorem depth_mono (o : 0 < δ) (l : y ≤ y') : (depth δ y : ℝ) ≤ depth δ y' := by unfold depth; gcongr

def states : Set (ℕ → ℝ × G) := {s | s 0 = (1 / 2, 1) ∧ ∀ i, (s i).1 ∈ Icc (T.lo i : ℝ) (T.hi i)}

structure Over (δ : ℝ) (s : ℕ → ℝ × G) (p : ℕ → Point φ) : Prop where
  pos : 0 < δ
  mem : s ∈ states T
  eq (i : ℕ) : (p i).n = depth δ (s i).1

theorem centre_mem : T.centre ∈ states T := by
  refine ⟨by simp [Tower.centre, T.zero], fun i => i.strong_induction_on fun i q => ?_⟩
  obtain rfl | rfl | l : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
  · simp [Tower.centre, T.zero]
  · norm_num [Tower.centre, T.one]
  · rw [Tower.centre, T.mid_eq i l]; exact Ioo_subset_Icc_self (T.maps i l _ (q _ (T.k_lt i l)))

theorem hi_lt_lo (h : l < i) : (T.hi l : ℝ) < T.lo i := by
  induction i, h using Nat.le_induction with
  | base => exact mod_cast T.hi_lt l
  | succ i _ q => have m := (centre_mem T).2 i; exact (q.trans_le (m.1.trans m.2)).trans (mod_cast T.hi_lt i)

variable {T}

theorem Over.le (h : Over T δ s p) (d) : ∀ i < d, ((p i).n : ℝ) ≤ depth δ (T.hi d) := fun i l =>
  h.eq i ▸ depth_mono h.pos (by linarith [(h.mem.2 i).2, hi_lt_lo T l, (h.mem.2 d).1, (h.mem.2 d).2])

variable [IsTopologicalGroup G] (τ : Tower.Term G)

end GaussianFoundations.Laurent.Dirichlet.AnalyticTower
