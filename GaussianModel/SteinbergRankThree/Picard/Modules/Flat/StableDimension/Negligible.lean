import GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.Defs

namespace SteinbergRankThree.Hodge.Family.Little

open GaussianFoundations Filter Topology

variable {Ω : Lin} [Tensor Ω] {V : Variety Ω} {𝓕 : Family V} {μ f g : ℕ → ℝ} {c : ℝ}

protected theorem add (h : 𝓕.Little μ f) (k : 𝓕.Little μ g) : 𝓕.Little μ fun n => f n + g n := fun _ e => by
  filter_upwards [h _ (half_pos e), k _ (half_pos e)] with n h k; linarith

theorem mono' (h : 𝓕.Little μ f) (l : ∀ᶠ n in 𝓕.𝒰, g n ≤ f n) : 𝓕.Little μ g := fun _ e => by filter_upwards [l, h _ e] with n using le_trans

theorem mono (h : 𝓕.Little μ f) (l : ∀ n, g n ≤ f n) : 𝓕.Little μ g := h.mono' (.of_forall l)

variable (p : ∀ᶠ n in 𝓕.𝒰, 0 < μ n)
include p

theorem const (l : c ≤ 0) : 𝓕.Little μ fun n => c * μ n := fun _ e => p.mono fun _ p => mul_le_mul_of_nonneg_right (l.trans e.le) p.le

theorem sum {α : Type*} {s : Finset α} {f : α → ℕ → ℝ} (h : ∀ a ∈ s, 𝓕.Little μ (f a)) : 𝓕.Little μ fun n => ∑ a ∈ s, f a n :=
  (Finset.sum_induction f (𝓕.Little μ) (fun _ _ => .add) ((const p le_rfl).mono (by simp)) h).mono (by simp)

end SteinbergRankThree.Hodge.Family.Little
