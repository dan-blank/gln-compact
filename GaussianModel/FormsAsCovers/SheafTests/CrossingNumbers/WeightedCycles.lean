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

structure IsPart (w : Weight Λ) (B u : P → ℝ) : Prop where
  div : B ∈ Y.Div
  le : u ≤ B
  main : ∃ c, 0 ≤ c ∧ ∀ p, 0 < π.e p → w (π.label p) ≠ 0 → B p - u p ≤ c * π.main p

end FormsAsCovers.Tests.Patch
