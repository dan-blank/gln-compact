import ForMathlib.Compatibility02.Lemmas

open Filter Topology InnerProductSpace

namespace SeveralVariables

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def LaplacianGE (u : ℂ → EReal) (c : ℝ) : Prop :=
  ∀ h : ℂ → ℝ, HarmonicAt h 0 → ∀ b < c,
    (∀ᶠ t in 𝓝 0, u t ≤ (h t + b * ‖t‖ ^ 2 : ℝ)) → u 0 ≠ h 0

structure PlurisubharmonicAt (w : E → EReal) (z : E) : Prop where
  upperSemicontinuousAt : UpperSemicontinuousAt w z
  ne_top : w z ≠ ⊤
  laplacianGE : ∀ γ : ℂ → E, AnalyticAt ℂ γ 0 → γ 0 = z → LaplacianGE (w ∘ γ) 0

end SeveralVariables
