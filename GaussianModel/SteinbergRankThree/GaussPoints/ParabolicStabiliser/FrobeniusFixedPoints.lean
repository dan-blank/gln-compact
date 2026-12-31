import GaussianModel.SteinbergRankThree.GaussPoints.ParabolicStabiliser.Levi
import GaussianModel.SteinbergRankThree.Shimura.Points

noncomputable section
namespace SteinbergRankThree.Gauss.Parabolic
open Filter Topology GaussianFoundations.Motives

variable [Datum] {p : ℕ} [Fact p.Prime] {s : Split ℚ_[p]} {ι : Qbar →+* PadicAlgCl p} {W W' : Set G} {c c' : ℝ} {n : ℕ}

def Many (W : Set G) (c : ℝ) (Y : Set CMPoint) : Prop :=
  ∃ t : Finset CMPoint, ↑t ⊆ Y ∧ (t : Set CMPoint).Pairwise (fun y y' => ∀ g ∈ W, G.toGt g • y ≠ y') ∧ c ≤ t.card

namespace Many
variable {Y Y' Y'' : Set CMPoint}

theorem mono (h : Many W c Y) (l : Y ⊆ Y') (w : W' ⊆ W := by rfl) (d : c' ≤ c := by rfl) : Many W' c' Y' :=
  h.imp fun _ h => ⟨h.1.trans l, h.2.1.imp fun _ _ k g m => k g (w m), d.trans h.2.2⟩

theorem split (h : Many W c Y) (l : Y ⊆ Y' ∪ Y'') : Many W (c / 2) Y' ∨ Many W (c / 2) Y'' := by
  classical
  obtain ⟨t, a, b, d⟩ := h
  rw [← t.card_filter_add_card_filter_not (· ∈ Y'), Nat.cast_add, ← add_halves c] at d
  refine (le_or_le_of_add_le_add d).imp (⟨_, fun y m => (Finset.mem_filter.1 m).2, b.mono (Finset.filter_subset ..), ·⟩)
    (⟨_, fun y m => ?_, b.mono (Finset.filter_subset ..), ·⟩)
  exact (l (a (Finset.mem_filter.1 m).1)).resolve_left (Finset.mem_filter.1 m).2

theorem nonempty (h : Many W c Y) (pos : 0 < c) : Y.Nonempty :=
  let ⟨_, a, _, d⟩ := h; Set.Nonempty.mono a (Finset.card_pos.1 (Nat.cast_pos.1 (pos.trans_le d)))

theorem smul (h : Many W c Y) (g : G) : Many ((g⁻¹ * · * g) ⁻¹' W) c ((G.toGt g • ·) '' Y) := by
  obtain ⟨t, a, b, d⟩ := h
  refine ⟨t.map ⟨_, MulAction.injective (G.toGt g)⟩, ?_, ?_, by simpa⟩ <;> rw [Finset.coe_map]
  · exact Set.image_mono a
  · rintro _ ⟨y, m, rfl⟩ _ ⟨y', m', rfl⟩ n u w e
    refine b m m' (fun e => n (e ▸ rfl)) _ w ?_
    simpa [mul_smul, inv_smul_eq_iff] using e

end Many

variable (s ι) in
structure Periodic where
  n : ℕ
  γ : G
  y : CMPoint
  levi : γ ∈ levi s
  ordinary : y.Ordinary ι s
  fixed : G.toGt (slopeAt s ^ n * γ) • y = y

@[simps] def Periodic.move {g : G} (m : g ∈ Parabolic.levi s) (x : Periodic s ι) : Periodic s ι where
  n := x.n
  γ := g * x.γ * g⁻¹
  y := G.toGt g • x.y
  levi := mul_mem (mul_mem m x.levi) (inv_mem m)
  ordinary := x.ordinary.smul (mem_levi_iff_single.1 m)
  fixed := by
    rw [← mul_smul, ← map_mul, mul_assoc, inv_mul_cancel_right, ← ((mem_levi_iff_commute.1 m).pow_right x.n).left_comm, map_mul, mul_smul, x.fixed]

def slice (Y : Set (Periodic s ι)) (n : ℕ) : Set CMPoint := {y | ∃ x ∈ Y, x.n = n ∧ x.y = y}

def Large (Y : Set (Periodic s ι)) : Prop := ∃ W ∈ 𝓝 (1 : G), ∃ c > 0, ∃ᶠ n in atTop, Many W (c * (p : ℝ) ^ (6 * n)) (slice Y n)

variable {Y Y' : Set (Periodic s ι)}

theorem slice_mono (l : Y ⊆ Y') : slice Y n ⊆ slice Y' n := fun _ ⟨x, m, e⟩ => ⟨x, l m, e⟩

theorem Many.split_slice {q} (h : Many W (c * q) (slice Y n)) (Y') :
    Many W (c / 2 * q) (slice (Y ∩ Y') n) ∨ Many W (c / 2 * q) (slice (Y \ Y') n) := by
  rw [div_mul_eq_mul_div]; exact h.split fun _ ⟨x, m, e⟩ => (em (x ∈ Y')).imp (⟨x, ⟨m, ·⟩, e⟩) (⟨x, ⟨m, ·⟩, e⟩)

variable (s ι) in
def typical : Filter (Periodic s ι) := by
  refine .comk (¬Large ·) (fun ⟨_, _, c, pos, f⟩ => ?_) (fun _ h _ l ⟨W, w, c, pos, f⟩ => h ⟨W, w, c, pos, f.mono fun _ m => m.mono (slice_mono l)⟩)
    fun Y h Y' k ⟨W, w, c, pos, f⟩ => ?_
  · obtain ⟨n, m⟩ := f.exists
    have := (Fact.out : p.Prime).pos
    obtain ⟨_, _, e, _⟩ := m.nonempty (by positivity); exact e
  · obtain f | f := frequently_or_distrib.1 (f.mono fun _ m => m.split_slice Y)
    · exact h ⟨W, w, _, half_pos pos, f.mono fun _ m => m.mono (slice_mono fun _ h => h.2)⟩
    · exact k ⟨W, w, _, half_pos pos, f.mono fun _ m => m.mono (slice_mono fun _ h => h.1.resolve_left h.2)⟩

end SteinbergRankThree.Gauss.Parabolic
