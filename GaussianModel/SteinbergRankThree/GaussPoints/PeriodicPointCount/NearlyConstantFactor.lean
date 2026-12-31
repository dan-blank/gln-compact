import GaussianModel.SteinbergRankThree.Separation.Contacts.Lattices
import GaussianModel.SteinbergRankThree.GaussPoints.Defs

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField ENNReal

def ordOf (r : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ := ⨆ θ > (0 : ℝ), .ofReal (θ * (r - f θ))

variable {f g h : ℝ → ℝ} {r r' ρ θ a C η : ℝ}

end SteinbergRankThree.Gauss.Count
