import GaussianModel.SteinbergRankThree.Adic.Ordinary

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass Half Filter Topology Matrix Module
open Fintype (card)
open Maass.Adic (Bounded share Kills)

attribute [-instance] NumberField.IsCMField.starRing

variable {σ : Scale} {ι κ : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]

theorem share_of_empty {F : Type} [NontriviallyNormedField F] (n : ¬∀ᶠ i in σ.𝒰, Nonempty (κ i)) (P : Adic.Cond F κ) : share P = 0 :=
  (Adic.share_le le_rfl fun Y _ => le_of_tendsto (Adic.tendsto_dim Y) ((σ.𝒰.eventually_not.2 n).mono fun i n => by
    have := not_nonempty_iff.1 n; simp)).antisymm (Adic.share_nonneg P)

variable [Datum] {a b : ∀ i, Matrix (ι i) (κ i) Cl} {r : ℝ}

omit [∀ i, Fintype (ι i)] in
theorem ordRank_of_empty (n : ¬∀ᶠ i in σ.𝒰, Nonempty (κ i)) (a : ∀ i, Matrix (ι i) (κ i) Cl) : ordRank a = 1 := by rw [ordRank, share_of_empty n, sub_zero]

theorem le_ordRank_of_norm (n : ∀ᶠ i in σ.𝒰, Nonempty (κ i)) (Y : ∀ i, Submodule Cl (κ i → Cl)) (C : ℝ)
    (l : ∀ᶠ i in σ.𝒰, ∀ x ∈ Y i, ‖x‖ ≤ Real.exp (C * σ.N i) * ‖a i *ᵥ x‖) (h : ∀ s < r, ∀ᶠ i in σ.𝒰, s * card (κ i) ≤ finrank Cl (Y i)) : r ≤ ordRank a := by
  refine le_of_forall_lt_imp_le_of_dense fun s p => le_sub_comm.1 ?_
  have k (Z) (w : Adic.Within Z (Kills a)) : Adic.dim Z ≤ 1 - s := le_of_tendsto (Adic.tendsto_dim Z) <| by
    filter_upwards [h s p, n, l, Adic.within_kills.1 w (-C - 1)] with i h n l w
    have d : Disjoint (Y i) (Z i) := Submodule.disjoint_def.2 fun x y z => by
      have := l x y
      grw [(pi_norm_le_iff_of_nonneg (by positivity)).2 (w x z), ← mul_assoc, ← Real.exp_add] at this
      have e : Real.exp (C * σ.N i + (-C - 1) * σ.N i) < 1 := by ring_nf; simpa using σ.N_pos i
      exact norm_le_zero_iff.1 (by nlinarith)
    have : (finrank Cl (Y i) + finrank Cl (Z i) : ℝ) ≤ card (κ i) := mod_cast (Submodule.finrank_add_finrank_le_of_disjoint d).trans (by simp)
    rw [div_le_iff₀ (by positivity)]; linarith
  exact Adic.share_le ((Adic.dim_nonneg _).trans (k (fun _ => ⊥) fun x _ z => by simp_all [Kills])) k

theorem le_ordRank_of_inverse (n : ∀ᶠ i in σ.𝒰, Nonempty (κ i)) {b : ∀ i, Matrix (κ i) (ι i) Cl} (k : Ordinary b) (e : ∀ᶠ i in σ.𝒰, b i * a i * b i = b i)
    (h : ∀ s < r, ∀ᶠ i in σ.𝒰, s * card (κ i) ≤ (b i).rank) : r ≤ ordRank a := by
  obtain ⟨C, l⟩ := k.bounded
  refine le_ordRank_of_norm n (fun i => LinearMap.range (b i).mulVecLin) C ?_ h
  filter_upwards [l, e]; rintro i l e _ ⟨x, rfl⟩
  simpa [← Matrix.mul_assoc, e] using Adic.norm_mulVec_le (Real.exp_nonneg _) l (a i *ᵥ b i *ᵥ x)

end SteinbergRankThree
