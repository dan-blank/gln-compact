import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.FiniteDepth.ArbitraryDepth

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations Lin.Sub Filter Topology RankTwoForms RankTwoForms.ValuedField

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {δ : ℝ}

namespace Coords

variable {ch : 𝒞.Charts Unit} {good : Val K → CMPoint → Prop} (al : 𝒞.IsAlgebraic) (W : RealWindows ch good) (De : Denominators ch) {P : Val K} {y : CMPoint}

theorem Denominators.sum {α : Type*} (s : Finset α) {c b} {κ a : α → ℝ} {r : α → Addr → Addr → Prop} (h : ∀ i ∈ s, De.Deep P y c (κ i) (a i) b (r i)) :
    De.Deep P y c (∑ i ∈ s, κ i) (∑ i ∈ s, a i) b fun u u' => ∃ i ∈ s, r i u u' := by
  classical
  induction s using Finset.induction with
  | empty => simpa using De.zero P y c b
  | insert a s n ih => simpa [Finset.sum_insert n] using De.add (h a (by simp)) (ih fun b m => h b (by simp [m]))

include al

include W De

end Coords
end SteinbergRankThree.Separation
