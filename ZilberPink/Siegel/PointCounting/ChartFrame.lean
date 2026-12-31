import ZilberPink.Modular.ModularTorusCounting.CountingLemmas
import ZilberPink.Siegel.PointCounting.Statement
import ZilberPink.Modular.ConvergentSeries.Main
import ZilberPink.Modular.ConvergentSeries.WeierstrassDivision
import ZilberPink.ModularCurves.LocalCount.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SiegelZilberPink.Count.SiegelChartFrame

noncomputable section

open Filter Topology ZilberPinkModular.F ZilberPinkModular.MixedModularTorusCount ZilberPinkModular.MixedModularTorusCount.PilaWilkieClassClosure

structure ChartFrameData (M : Model) (β L : Type) where
  T : ℕ → ℝ
  g : Chc M
  G : ℕ → β → (Fin M.K → ℂ) → ℂ
  Rp : ℕ → L → MvPolynomial (M.ι ⊕ Fin M.K) ℂ
  s' : ℕ
  ℓ : ℕ
  r : ℕ
  μ : Fin s' → Fin M.K → ℚ
  μ' : Fin ℓ → Fin M.K → ℚ
  κ : Fin M.K → Fin s' → ℚ
  κ' : Fin M.K → Fin ℓ → ℚ
  B : ℕ → (Fin ℓ → ℂ) →ₗ[ℂ] (Fin r → ℂ)
  ρ : ℕ → (Fin r → ℂ) →ₗ[ℂ] (Fin ℓ → ℂ)
  Pm : M.ι → ℕ → MvPolynomial M.ι ℂ

end

end SiegelZilberPink.Count.SiegelChartFrame
