import GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.Defs

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
open scoped ENNReal

def successive {α : Type*} (l : Filter α) : ℕ → Filter (List α)
  | 0 => pure []
  | r + 1 => (successive l r).bind fun E => l.map (· :: E)

@[simp] theorem eventually_successive_zero {α : Type*} {l : Filter α} {q : List α → Prop} : (∀ᶠ E in successive l 0, q E) ↔ q [] := .rfl

structure Shape (F : Lin) where
  (A C : F.Sub Unit)
  a : ℝ
  r : ℕ

end SteinbergRankThree.Gauss
