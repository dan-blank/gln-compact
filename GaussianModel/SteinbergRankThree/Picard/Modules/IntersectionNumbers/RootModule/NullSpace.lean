import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Defs
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RootModule.Cells

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Lower

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {R p : Frame Ω G P}
  {N A Z : Ω.Sub Unit} {Q : Set Site} {γ E : Profile G} {δ : ℝ}

variable (S) in
theorem Lower.exists_isCell : ∃ E, IsCell S E ∧ 0 < E 1 := exists_pos <| by
  have s := thin_support (interior_mem_nhds.2 S.nhd_mem)
  filter_upwards [thin_ne_zero, s, tendsto_star.eventually s, (tendsto_peak_thin.const_mul (100 * S.bound)).eventually_le_const (u := 1) (by simp)]
    with E using .mk

variable (R p N A Q) in
structure Based : Prop where
  mem : R ∈ v.frames
  base : p ∈ v.frames
  wide : 1 ≤ p.width
  «over» : (sys N A).Over v.const v.field
  apart : Disjoint R.sites p.sites
  subset : R.sites ∪ p.sites ⊆ Q
  source : On (Q \ (R.sites ∪ p.sites)) N
  kernel : On (Q \ (R.sites ∪ p.sites)) A

variable [IsRich Ω]

variable (R p N A γ E δ Z) in
def NearlyInThickJets : Prop := exc Z (v.jets R E (v.jets p γ.star A)) ≤ δ * (R.unit * E.area * (p.unit * γ.area * exc N A))

variable {v}

theorem NearlyInThickJets.mono (h : NearlyInThickJets v R p N A Z γ E δ) {ε} (l : δ ≤ ε) : NearlyInThickJets v R p N A Z γ E ε :=
  h.trans <| mul_le_mul_of_nonneg_right l <| mul_nonneg (mul_nonneg R.unit_pos.le E.area_nonneg) (mul_nonneg (mul_nonneg p.unit_pos.le γ.area_nonneg) (exc_nonneg ..))

variable (v)

end SteinbergRankThree.Picard.Modules
