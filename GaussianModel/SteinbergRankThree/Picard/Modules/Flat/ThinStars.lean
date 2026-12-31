import GaussianModel.SteinbergRankThree.Surface.Variety
import GaussianModel.SteinbergRankThree.Surface.Uniqueness.Product

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset Stars

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {α φ γ : ℕ → Profile G}

variable (G) in
def late : Filter (ℕ → Profile G) where
  sets := {T | ∃ s : ℕ → Set (Profile G), (∀ n, s n ∈ thin G) ∧ ∀ α, (∀ n, α n ∈ s n) → α ∈ T}
  univ_sets := ⟨fun _ => .univ, by simp⟩
  sets_of_superset h s := h.imp fun _ h => ⟨h.1, fun p m => s (h.2 p m)⟩
  inter_sets := fun ⟨_, s, h⟩ ⟨_, t, k⟩ => ⟨_, fun n => inter_mem (s n) (t n), fun p m => ⟨h p (m · |>.1), k p (m · |>.2)⟩⟩

instance : (late G).NeBot := ⟨fun h => by
  obtain ⟨s, m, h⟩ := empty_mem_iff_bot.2 h
  choose α a using fun n => Filter.nonempty_of_mem (m n)
  exact h α a⟩

variable (S) in
structure IsThin (α : ℕ → Profile G) : Prop where
  tendsto : Tendsto α atTop (thin G)
  ne_zero (n) : α n ≠ 0
  small (n) : tsupport (α n) ⊆ S.nhd
  wide (n) : S.bound * (α n).peak ≤ 1

theorem IsThin.area_pos (t : IsThin S α) (n) : 0 < (α n).area := Divisor.area_pos.2 (t.ne_zero n)

theorem IsThin.tendsto_peak (t : IsThin S α) : Tendsto (fun n => (α n).peak) atTop (𝓝 0) := tendsto_peak_thin.comp t.tendsto

variable (S) in
structure Outer (α φ : ℕ → Profile G) : Prop extends IsThin S α where
  inside (n) : (φ n).Inside (α n)
  ratio : Tendsto (fun n => (α n).area / (φ n).area) atTop (𝓝 1)

variable (S) in
structure Cells (φ γ : ℕ → Profile G) : Prop where
  leaf : IsThin S φ
  root : IsThin S γ
  edge : ∃ α, Outer S α φ ∧ ∀ n, InGraphs (α n) (γ n) (φ n)
  base : ∃ α, Outer S α fun n => (γ n).star

variable [IsRich Ω] {v : S.Var} [v.Pointed] (𝓕 : Family v.variety) {T R : ℕ → Frame Ω G P} {w r Λ c : ℝ}

structure HasWidth (T : ℕ → Frame Ω G P) (w : ℝ) : Prop where
  mem (n) : T n ∈ v.frames
  one_le : ∀ᶠ n in 𝓕.𝒰, 1 ≤ (T n).width
  tendsto : Tendsto (fun n => (T n).width / 𝓕.unit n) 𝓕.𝒰 (𝓝 w)

variable {𝓕}

theorem IsThin.tendsto_div (t : IsThin S α) : Tendsto (fun n => S.bound * (α n).peak / 𝓕.unit n) 𝓕.𝒰 (𝓝 0) :=
  ((t.tendsto_peak.mono_left 𝓕.le_atTop).const_mul _).div_atTop 𝓕.large

namespace HasWidth

theorem of_eq (m : ∀ n, T n ∈ v.frames) (p : 0 < w) (e : ∀ᶠ n in 𝓕.𝒰, (T n).width = w * 𝓕.unit n) : HasWidth 𝓕 T w :=
  ⟨m, by filter_upwards [e, (𝓕.large.const_mul_atTop p).eventually_ge_atTop 1] with n e l using l.trans e.ge,
    tendsto_const_nhds.congr' (e.mono fun n e => eq_div_of_mul_eq (𝓕.unit_pos n).ne' e.symm)⟩

variable (h : HasWidth 𝓕 T w)
include h

theorem fits (t : IsThin S α) : ∀ᶠ n in 𝓕.𝒰, S.Fits (T n) (α n) := h.one_le.mono fun n l => ⟨v.subset (h.mem n), t.small n, (t.wide n).trans l⟩

theorem width (t : IsThin S α) (l : w < c) : ∀ᶠ n in 𝓕.𝒰, v.variety.Width (v.pad (T n) (α n)) (c * 𝓕.unit n) := by
  filter_upwards [h.fits t, (h.tendsto.add (t.tendsto_div.const_mul 2)).eventually_le_const (u := c) (by simpa)] with n f l
  exact (v.width_pad (h.mem n) f (t.ne_zero n) (by simp)).mono ((div_le_iff₀ (𝓕.unit_pos n)).1 (le_trans (le_of_eq (by ring)) l))

omit h in
theorem null (h : HasWidth 𝓕 T 0) (t : IsThin S α) : 𝓕.Null fun n => v.pad (T n) (α n) := fun _ e => (h.width t e).mono fun _ h => .of_width h e.le

end HasWidth

variable {I : Type} [Fintype I] {L : I → ℕ → Frame Ω G P} {α φ : I → ℕ → Profile G} {w : I → ℝ} (h : ∀ i, HasWidth 𝓕 (L i) (w i))
include h

end SteinbergRankThree.Picard.Modules
