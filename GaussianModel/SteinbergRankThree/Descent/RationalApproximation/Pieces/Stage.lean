import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.Slopes
import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.PieceSections

noncomputable section
namespace SteinbergRankThree.Descent.Pieces
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties RankTwoForms Filter Topology

variable {K F : RankTwoForms.Ground} (e : K.Hom F)

structure Stage (M : Sys (Fun F.k)) (μ v w Λ ε : ℝ) where
  (X Z : ℕ → Sys (Fun F.k))
  R : ℕ → Sys (Fun K.k)
  σ : ℝ
  pos : 0 < σ
  x : F.S.V.family.Over X
  z : F.S.V.family.Rational Z ∧ ∑ i, F.S.V.family.deg Z i ≤ 2 * μ
  r : K.S.V.family.Rational R ∧ ∑ i, K.S.V.family.deg R i ≤ μ
  hull_x : v ≤ σ * F.S.V.family.hull X Λ
  hull_z : w ≤ F.S.V.family.hull Z Λ
  term : ∀ᶠ n in hyperfilter ℕ, (X n * M).IsSub F.S.V.const (Z n) ∧ σ * (Z n).rank ≤ (X n * M).rank ∧
    ∃ s E, Lies e (X n) (R n) s E ∧ σ * (s * (R n).rank) ≤ (X n).rank ∧ σ * E ≤ ε * (X n).rank

variable {N : (Fun F.k).Sub Unit} {A B : (Fun K.k).Sub Unit} {M : Sys (Fun F.k)} {a μ v w Λ ε s r : ℝ}

variable {e} in
theorem _root_.SteinbergRankThree.Descent.Lies.rank_le {X R} (h : Lies e X R s ε) : X.rank ≤ R.rank := by
  obtain ⟨N, R, A, -, -, -, le, rfl, rfl, -⟩ := h
  simpa using excess_mono₃ le (le_refl (Fun.map e.emb A))

end SteinbergRankThree.Descent.Pieces
