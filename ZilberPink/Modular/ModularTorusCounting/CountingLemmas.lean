import Mathlib
import ZilberPink.Modular.ModularTorusCounting.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.MixedModularTorusCount.PilaWilkieClassClosure

noncomputable section

open Filter Topology ZilberPinkModular.F ZilberPinkModular.MixedModularTorusCount

structure FrameConstructionData (n k c c' : ℕ) where
  pr : Fin c → Fin n × Fin n
  Gs : Finset (MvPolynomial (Kap n k) ℂ)
  T : ℕ → ℝ
  a : ℕ → Fin c' → Fin k → ℤ
  g : ℕ → X (n + k) 0 → Dta c c' → ℤ
  sq : Fin (n + k) → ℚ
  s' : ℕ
  ℓ : ℕ
  μ : Fin s' → Fin (n + k) → ℚ
  μ' : Fin ℓ → Fin (n + k) → ℚ
  κ : Fin (n + k) → Fin s' → ℚ
  κ' : Fin (n + k) → Fin ℓ → ℚ
  x0 : ℕ → X (n + k) 0
  Pm : Dta c c' → ℕ → MvPolynomial (Dta c c') ℂ

end

end ZilberPinkModular.MixedModularTorusCount.PilaWilkieClassClosure
