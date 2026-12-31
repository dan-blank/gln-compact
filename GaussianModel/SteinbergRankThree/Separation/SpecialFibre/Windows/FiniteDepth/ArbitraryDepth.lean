import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.FiniteDepth.Excess
import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Windows.Defs

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations Lin.Sub Filter Topology MeasureTheory RankTwoForms RankTwoForms.ValuedField

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {J : Type} [Finite J] {N : ℕ} {ε κ : ℝ}

namespace Coords
variable (P : Val K) (y : CMPoint) (l : J → 𝒞.Letter Unit)

@[fun_prop] theorem continuous_letterSum {T : Type} [TopologicalSpace T] {u v : T → Addr} (a : Continuous u) (b : Continuous v) :
    Continuous fun t => letterSum P y l (u t) (v t) := by
  unfold letterSum; fun_prop

def deepMean (Y : P.L.Sub (J × Unit)) (b R : ℝ) (u : Addr) : ℝ := mean R fun t => boundedElementaryDivisorRank b (letterSum P y l (u + t) 0) Y

def movedLetters (w : Addr) (j : J) : 𝒞.Letter Unit := { l j with shift := w * (l j).isogeny.1.1 + (l j).shift }

@[simp] theorem letterSum_moved (w u v) : letterSum P y (movedLetters l w) u v = letterSum P y l (w + u) v := by
  simp only [letterSum, Letter.val, movedLetters, add_comm w, add_mul, add_assoc]

@[simp] theorem deepMean_moved (w Y b R u) : deepMean P y (movedLetters l w) Y b R u = deepMean P y l Y b R (w + u) := by simp [deepMean, add_assoc]

variable {l}

variable {P y}

variable {ch : 𝒞.Charts Unit} {good : Val K → CMPoint → Prop} (al : 𝒞.IsAlgebraic) (W : RealWindows ch good) (De : Denominators ch)
include al W De

end Coords
end SteinbergRankThree.Separation
