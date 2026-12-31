import GaussianModel.SteinbergRankThree.Frames.Forms.FrameInclusion.LocalOperators
import GaussianModel.SteinbergRankThree.Lamination.Products.SectionsOfCopies
import GaussianModel.SteinbergRankThree.Lamination.Space

noncomputable section

namespace SteinbergRankThree.Lam.Label

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Set
open scoped Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (L : Label K Hs Γ G) {V Z : Set G} {x y : Bop K}

structure Second where
  (u v : Bop K)
  sites : Set Site
  countable : sites.Countable
  subset : L.sites ⊆ sites
  disjoint : Disjoint sites L.chart.sites
  on_u : u.On sites
  on_v : v.On sites
  norm_u : ‖u‖ ≤ 1
  norm_v : ‖v‖ ≤ 1
  mul : v * u = L.cut univ
  cut_u : L.cut univ * u = 0
  v_cut : v * L.cut univ = 0

end SteinbergRankThree.Lam.Label
