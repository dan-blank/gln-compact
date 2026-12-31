import GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.SignedRestrictions
import GaussianModel.FormsAsCovers.SheafTests.Main

noncomputable section
namespace FormsAsCovers.Tests.Patch
open Filter Space Sheaves
open MvPolynomial (X)
variable {P Λ : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} (π : Patch Y k Λ) {w : Weight Λ} {B Z u : P → ℝ} {c : ℝ}
  {G : Fin k × Fin k → P → ℝ}

structure IsSplit (u : P → ℝ) (G : Fin k × Fin k → P → ℝ) : Prop where
  div (x) : G x ∈ Y.Div
  nonneg (x) : 0 ≤ G x
  below (x) : Below (G x) (π.piece x.1 x.2)
  sum : ∑ x, G x = u

theorem exists_split (d : u ∈ Y.Div) (n : 0 ≤ u) (b : Below u π.e) : ∃ G, π.IsSplit u G := by
  obtain ⟨c, hc, l⟩ := b
  have q (x : Fin k × Fin k) := smul_nonneg hc (π.piece_nonneg x.1 x.2)
  obtain ⟨G, g, s⟩ := exists_parts .univ (fun x => Y.Div.smul_mem c (π.piece_div _ _)) q d n fun p => by
    obtain ⟨i, j, e⟩ := π.exists_piece p
    exact le_trans (by simpa [e] using le_of_abs_le (l p)) (Finset.single_le_sum (fun x _ => q x) (Finset.mem_univ (i, j)) p)
  exact ⟨G, fun x => (g x).1, fun x => (g x).2.1, fun x => ⟨c, hc, fun p => (abs_of_nonneg ((g x).2.1 p)).trans_le (((g x).2.2 p).trans inf_le_right)⟩, s⟩

def cycle (w : Weight Λ) (G : Fin k × Fin k → P → ℝ) : Poly P := ∑ x, X (G x) * π.form w x.1 x.2

structure IsPart (w : Weight Λ) (B u : P → ℝ) : Prop where
  div : B ∈ Y.Div
  le : u ≤ B
  main : ∃ c, 0 ≤ c ∧ ∀ p, 0 < π.e p → w (π.label p) ≠ 0 → B p - u p ≤ c * π.main p

namespace IsSplit
variable {π} (g : π.IsSplit u G) (h : π.IsPart w B u)
include g h

theorem res_far (dZ : Z ∈ Y.Div) : ∀ᶠ T in Y.rich, ∀ a χ t, T.IsTest (T.LiesOn (Z ⊓ π.e)) a χ → π.IsFar T w Z χ t →
    ∀ F : T.Formal B, F.In (T.LiesOn Z) → F.res B t = ∑ x, F.res (G x) (T.op (π.form w x.1 x.2) χ) := by
  obtain ⟨c, hc, l⟩ := h.main
  have d : B - u ∈ Y.Div := sub_mem h.div (g.sum ▸ sum_mem fun x _ => g.div x)
  have b (x) : Below (G x) B := .of_le (g.nonneg x) ((Finset.single_le_sum (fun x _ => g.nonneg x) (Finset.mem_univ x)).trans (g.sum ▸ h.le))
  have b' : Below (B - u) B := .of_le (sub_nonneg.2 h.le) (sub_le_self _ (g.sum ▸ Finset.sum_nonneg fun x _ => g.nonneg x))
  filter_upwards [π.vanishes dZ d hc fun p _ => l p, eventually_div d, eventually_all.2 fun x => eventually_div (g.div x)] with T v d e a χ t m far F f
  have := f.res_sum (thick_liesOn Z) far.additive (G := fun x => Option.elim x (B - u) G)
    (Option.forall.2 ⟨⟨⟨d, sub_nonneg.2 h.le⟩, b'⟩, fun x => ⟨⟨e x, g.nonneg x⟩, b x⟩⟩) .univ
  simp only [Fintype.sum_option, Option.elim, g.sum, sub_add_cancel] at this
  rw [this, f.res_congr (s := 0) (thick_liesOn Z) ⟨d, sub_nonneg.2 h.le⟩ b' (v a χ t m far), map_zero, zero_add]
  refine Finset.sum_congr rfl fun x _ => f.res_congr (thick_liesOn Z) ⟨e x, g.nonneg x⟩ (b x) fun N z n => far.cycle z ?_
  obtain ⟨c, hc, l⟩ := g.below x
  exact n.of_le c (fun p _ => le_of_abs_le (l p)) hc

theorem res_eq_cycle (dZ : Z ∈ Y.Div) : ∀ᶠ T in Y.rich, ∀ Q a χ t, T.IsThick Q → (∀ M, Q M → T.LiesOn B M → T.LiesOn Z M) → T.Additive Q χ →
    T.IsTest (T.LiesOn (Z ⊓ π.e)) a χ → π.IsFar T w Z χ t → ∀ M, Q M → T.res B t M = T.op (π.cycle w G) χ M := by
  filter_upwards [g.res_far h dZ, eventually_all.2 fun x => eventually_div (g.div x)] with T r e Q a χ t q l add test far M m
  refine (r a χ t test far (T.formal B M) fun D e b => l _ (q.cone e m) ((T.formal B M).in_self e b)).trans ?_
  simp only [cycle, map_sum, LinearMap.sum_apply, Finset.sum_apply, op_mul]
  exact Finset.sum_congr rfl fun x _ => q.res_eq_op ⟨e x, g.nonneg x⟩ (q.additive_op add _) m

end IsSplit
end FormsAsCovers.Tests.Patch
