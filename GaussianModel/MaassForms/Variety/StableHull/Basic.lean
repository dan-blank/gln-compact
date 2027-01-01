import GaussianModel.MaassForms.Variety.StableHull.Main

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X Y K V Z : ∀ n, Sys (Ω n)} {N A A' B C : ∀ n, (Ω n).Sub Unit} {a b : ι → ℝ} {κ : I → ℝ} {c ε σ θ u Λ Λ' D : ℝ} {i : ι}

open Stable

theorem hullAt_le_hull_mul (𝓕 : Varieties Ω ι) (e : 0 < ε) : ∃ δ > 0, ∀ {X V a b Λ}, 𝓕.Over X → 𝓕.Box V a →
    (∀ i, 0 < b i ∧ b i ≤ δ * a i) → 0 ≤ Λ → 𝓕.hullAt X b Λ ≤ 𝓕.hull (X * V) Λ + ε * Λ := by
  classical
  refine (hullAt_le_hullIn 𝓕 e).imp fun δ ⟨d, h⟩ => ⟨d, fun {X V a b Λ} x v w l => ?_⟩
  have o := x.mul v.even.over
  rw [← hullOver_univ o l]
  refine ge_of_tendsto ((tendsto_hullOver .univ o l).add_const _) ((eventually_absorbed_sys_mul _ v.even.over).mono fun T ab => ?_)
  rw [T.unit_univ, mul_comm X, ← mul_assoc]
  exact h x (T.isPad_mul v ab) (fun i => ⟨(w i).1, (w i).2.trans (by gcongr; exact le_add_of_nonneg_left (T.width_pos i).le)⟩) l

theorem Stable.piece_of_quotient (x : 𝓕.Over fun n => sys (N n) (A n)) (f : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (B n))
    (share : Tendsto (fun n => exc (N n) (A n ⊔ B n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ)) :
    Piece 𝓕 (fun n => sys (N n) (A n ⊔ B n)) (fun n => exc (N n) (A n ⊔ B n) / exc (N n) (A n)) σ := by
  refine ⟨share, ?_⟩
  filter_upwards [x, f] with n x f
  rw [Sys.over_sys] at x ⊢
  exact (exc_nonneg (N n) (A n ⊔ B n)).eq_or_lt'.imp (by rw [·, zero_div]) fun p => ⟨x.1, Class.sup _ x.2.1 f, p⟩

variable [DecidableEq ι] {s : Finset ι}

theorem hullOver_quotient (x : 𝓕.Over fun n => sys (N n) (A n)) (f : ∀ᶠ n in 𝓕.𝒰, 𝓕.field n (B n))
    (share : Tendsto (fun n => exc (N n) (A n ⊔ B n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ)) (l : 0 ≤ Λ) :
    σ * (Λ - 𝓕.hullOver s (fun n => sys (N n) (A n ⊔ B n)) Λ) ≤ Λ - 𝓕.hullOver s (fun n => sys (N n) (A n)) Λ := by
  rw [mul_sub]
  refine le_of_tendsto_of_tendsto (((tendsto_term s share).mul_const Λ).sub ((piece_of_quotient x f share).tendsto_curry s l))
    ((tendsto_curry_hullOver s x (.of_forall fun _ => l) tendsto_const_nhds).const_sub Λ) (eventually_curry_iff.2 (.of_forall fun T => ?_))
  filter_upwards [x, T.over] with n x t
  have u := T.unit_pos s n
  have ⟨k, _, r⟩ := Sys.over_sys.1 x
  simp only [mul_comm (T.sys n)]
  linear_combination (norm := (apply le_of_eq; field))
    Sys.deficit_mul_quot k t (mul_nonneg l u.le) (le_sup_left : A n ≤ A n ⊔ B n) / (exc (N n) (A n) * T.unit s n)

theorem hullOver_mix {α : Type} [Fintype α] {Y : α → ∀ n, Sys (Ω n)} {p : I → α → ℝ} {q : α → ℝ} (y : ∀ j, 𝓕.Over (Y j))
    (h : ∀ᶠ n in 𝓕.𝒰, (X n).IsMix (𝓕.const n) (p n) (Y · n)) (t : Tendsto p 𝓕.𝒰 (𝓝 q)) (l : 0 ≤ Λ) :
    𝓕.hullOver s X Λ = ∑ j, q j * 𝓕.hullOver s (Y j) Λ := by
  have x : 𝓕.Over X := by filter_upwards [h, eventually_all.2 y] with n h using h.over (𝓕.term n).le
  refine tendsto_nhds_unique ((tendsto_hullOver s x l).congr fun T => ?_) (tendsto_finsetSum _ fun j _ => (tendsto_hullOver s (y j) l).const_mul _)
  exact hullIn_mix (h.mono fun n h => h.mul_left (T.sys n)) (fun j => T.over.mul (y j)) (tendsto_pi_nhds.1 t) (T.unit_pos s) l

structure Pad.IsMinimiserWithShare (T : 𝓕.Pad) (s : Finset ι) (X K : ∀ n, Sys (Ω n)) (Λ σ : ℝ) : Prop where
  isSub : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (T.sys n * X n)
  le : ∀ᶠ n in 𝓕.𝒰, (T.sys n * X n).size - (K n).size + Λ * T.unit s n * (K n).rank ≤
    (T.sys n * X n).rank * (T.sys n * X n).hull (𝓕.const n) (Λ * T.unit s n)
  share : Tendsto (fun n => (K n).rank / (T.sys n * X n).rank) 𝓕.𝒰 (𝓝 σ)

theorem Pad.exists_minimises (T : 𝓕.Pad) (s) (x : 𝓕.Over X) (l : 0 ≤ Λ) : ∃ K σ, T.IsMinimiserWithShare s X K Λ σ := by
  obtain ⟨K, k⟩ := Filter.skolem.1 (Eventually.mono (T.over.mul x) fun n o => Sys.exists_minimiser o.source (mul_nonneg l (T.unit_pos s n).le))
  refine ⟨K, _, k.mono fun _ h => h.1, ?_, 𝓕.tendsto_lim (a := 0) (b := 1) (k.mono fun n h =>
    ⟨div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _), div_le_one_of_le₀ h.1.rank_le (Sys.rank_nonneg _)⟩)⟩
  filter_upwards [k, T.over.mul x] with n k o using (k.2.1.symm.trans (o.raw_eq_rank_mul_hull _)).le

theorem Pad.IsMinimiserWithShare.hullOver_le {T : 𝓕.Pad} (k : T.IsMinimiserWithShare s X K Λ σ) (x : 𝓕.Over X) (l : 0 ≤ Λ) (l' : 0 ≤ u) :
    𝓕.hullOver s X u ≤ σ * 𝓕.hullOver s K u + (𝓕.hullIn (T.sys * X) (T.unit s) Λ - σ * Λ) := le_of_forall_pos_le_add fun ε e => by
  rw [add_assoc]
  refine T.hullOver_le_sub x l' ?_ k.share
  filter_upwards [k.isSub, k.le, T.over.mul x,
    ((tendsto_hullIn (T.over.mul x) (T.unit_pos s) l).sub (k.share.mul_const Λ)).eventually_le_const (lt_add_of_pos_right _ e)] with n k le o h
  have := T.unit_pos s n
  have : 0 < (T.sys n * X n).rank := o.pos
  rw [Pi.mul_apply] at h
  exact ⟨k, by linear_combination (norm := (apply le_of_eq; field)) le + T.unit s n * (T.sys n * X n).rank * h⟩

theorem Pad.IsMinimiserWithShare.deficit_le {T : 𝓕.Pad} (k : T.IsMinimiserWithShare s X K Λ σ) (x : 𝓕.Over X) (l : 0 ≤ Λ) :
    σ * (Λ - 𝓕.hullOver s K Λ) ≤ 𝓕.hullIn (T.sys * X) (T.unit s) Λ - 𝓕.hullOver s X Λ := by
  linear_combination k.hullOver_le x l l

theorem Pad.IsMinimiserWithShare.deficit_add_le {T : 𝓕.Pad} (k : T.IsMinimiserWithShare s X K Λ σ) (x : 𝓕.Over X) (l : 0 ≤ Λ) (l' : 0 ≤ u) :
    σ * (u - 𝓕.hullOver s K u) + (u - Λ) * (1 - σ) ≤ u - 𝓕.hullOver s X u := by
  linear_combination k.hullOver_le x l l' + hullIn_le (T.over.mul x) (T.unit_pos s) l

theorem Bounded.late (x : 𝓕.Bounded X) (s) : ∀ᶠ Λ in atTop, ∀ᶠ T : 𝓕.Pad in 𝓕.late s, ∀ Λ' ≥ Λ,
    𝓕.hullIn (T.sys * X) (T.unit s) Λ' = 𝓕.hullIn (T.sys * X) (T.unit s) Λ :=
  let ⟨o, _, _, e, h⟩ := x; (eventually_gt_atTop _).mono fun _ => h.late o e

end
end Maass.Varieties
