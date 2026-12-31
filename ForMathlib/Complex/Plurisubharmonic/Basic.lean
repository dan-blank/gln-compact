import ForMathlib.Complex.Plurisubharmonic.Defs

open Filter Topology Set Metric Real InnerProductSpace

namespace SeveralVariables

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [NormedAddCommGroup F] [NormedSpace ℂ F] {w w₁ w₂ : E → EReal}
  {φ : E → ℝ} {z : E} {U V : Set E}

theorem PlurisubharmonicAt.comp {g : E' → E} {x : E'} (h : PlurisubharmonicAt w (g x))
    (hg : AnalyticAt ℂ g x) : PlurisubharmonicAt (w ∘ g) x :=
  ⟨h.1.comp hg.continuousAt, h.2,
    fun γ hγ centre ↦ h.laplacianGE (g ∘ γ) (hg.comp_of_eq hγ centre) (congrArg g centre)⟩

end SeveralVariables
