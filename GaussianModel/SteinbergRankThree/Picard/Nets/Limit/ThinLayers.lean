import GaussianModel.SteinbergRankThree.Picard.Nets.Koszul.Main
import GaussianModel.SteinbergRankThree.Picard.Nets.Sections.Main
import GaussianModel.SteinbergRankThree.Lamination.Dimension.Main

noncomputable section

namespace SteinbergRankThree.Lam.Label

open GaussianFoundations Maass RankTwoForms Half Picard Filter MeasureTheory Finset
open scoped NNReal ENNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  [Group Γ] [MulAction Γ P] [MulAction Γ H] (L : Label K P Γ H) {μ ν l A B : Picard.Line P Γ H} {u : ℝ} {h : ℕ} {q : Fin h → σ → H → P → Cl}

def line (u : ℝ) (μ : Picard.Line P Γ H) : L.Sub := L.T (μ.cocycle u) (μ.weight u)

variable [IsLamination P Γ H] [LeafAction P Γ] {p : Polarisation P Γ}

end SteinbergRankThree.Lam.Label
