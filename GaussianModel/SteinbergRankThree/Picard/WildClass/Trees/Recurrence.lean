import GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.EdgeValues
import GaussianModel.SteinbergRankThree.Picard.WildClass.Defs
import GaussianModel.SteinbergRankThree.Picard.WildClass.Defs
import GaussianModel.SteinbergRankThree.Lamination.Cells.Grids
import GaussianModel.SteinbergRankThree.Surface.Ultraproduct
import GaussianModel.SteinbergRankThree.Lamination.Forests.Frames
import GaussianModel.SteinbergRankThree.Lamination.Ideals.Sections
import GaussianModel.SteinbergRankThree.Separation.DiagonalIdeals
import GaussianModel.SteinbergRankThree.Lamination.FrameRank.TilingJets
import GaussianModel.SteinbergRankThree.Surface.Extension.ConstantChange

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Bundles Function Finset MeasureTheory Filter Topology
open scoped Pointwise

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Fintype ι]

section

variable {G : HaarGroup} {P : Type} [MulAction G P] (g h : G) (α : Profile G)

def turned : Profile G := (g • α).about h⁻¹

@[simp] theorem area_turned : (turned g h α).area = α.area := by simp [turned]

@[simp] theorem peak_turned : (turned g h α).peak = α.peak := by simp [turned]

end

namespace TestTree

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒯 : TestTree K} {j : SitedFieldEmbedding K Ω} (𝒱 : 𝒯.Values j) {d E ε t p : ℝ}
  {k : Gt → ℝ} {U Z : Set Gt} {F R : Framing K}

variable (𝒯 F) in
theorem exists_places : ∃ g : ℕ → Equiv.Perm Site, Copies ∅ 𝒯.B g ∧ ∀ a, Disjoint F.source.sites (g a '' 𝒯.B) :=
  exists_copies ℕ Set.countable_empty 𝒯.countable F.source.countable (by simp)

@[simps] def pair (top : F.source.space = ⊤) (g : 𝔾) (t : ℝ) (U : Set Gt) : Pair Ω 𝔾 Lam.Point where
  T := (F.frame.translate g).map j
  N s := (range ⌊t * 𝒯.size s⌋₊).inf fun a => value 𝒱 F ((𝒯.exists_places F).choose a) s ((· * g) ⁻¹' U)
  sites := F.source.sites ∪ ⋃ a, (𝒯.exists_places F).choose a '' 𝒯.B
  countable := F.source.countable.union (Set.countable_iUnion fun _ => 𝒯.countable.image _)
  subset := Set.subset_union_left
  le := by simp [top]
  on_N _ := inf_induction (On _).top (fun _ a _ => (On _).inf a) fun a _ =>
    On.mono (on_value ..) (Set.union_subset_union_right _ (Set.subset_iUnion_of_subset a le_rfl))

variable (h : 𝒯.Lattices) (N : 𝒯.Numbers d E k) (cont : Continuous k) (meas : MeasurableSet U) (bdd : IsCompact (closure U)) (sparse : Sparse logSpread U)
include h N cont meas bdd sparse

end SteinbergRankThree.Picard.Wild.TestTree
