import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.AdditionLaw.Defs
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.Defs

noncomputable section
namespace SteinbergRankThree.Separation.Matching
open GaussianFoundations Lin.Sub Filter Topology Coords
open scoped Pointwise

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {good : Val K → CMPoint → Prop} {ε δ : ℝ}

variable (𝒞 good) in
structure Laws : Prop where
  algebraic : 𝒞.IsAlgebraic
  windows : 𝒞.Windows good
  translation : 𝒞.Translation good

section
variable {ι : Type} [Fintype ι] {ch : 𝒞.Charts ι} {P : Val K} {y : ι → CMPoint} {κ κ' : ℝ} {r r' : (ι → Addr) → (ι → Addr) → Prop}

variable (ch P y κ r) in
def Splits : Prop := ∀ᶠ s in 𝓝 0, ch.Apart P y (levelCell 1 s) κ r

theorem Splits.mono (h : Splits ch P y κ r) (l : κ ≤ κ') (k : ∀ u u', r' u u' → r u u') : Splits ch P y κ' r' := Eventually.mono h fun _ h => h.mono le_rfl l k

theorem Splits.sum {α : Type*} (s : Finset α) {κ : α → ℝ} {r : α → (ι → Addr) → (ι → Addr) → Prop} (h : ∀ a ∈ s, Splits ch P y (κ a) (r a)) :
    Splits ch P y (∑ a ∈ s, κ a) fun u u' => ∃ a ∈ s, r a u u' := (s.eventually_all.2 h).mono fun _ => .sum s

end

end SteinbergRankThree.Separation.Matching
