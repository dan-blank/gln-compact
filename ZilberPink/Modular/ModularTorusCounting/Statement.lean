import Mathlib
import ZilberPink.Modular.Statement
import ZilberPink.Modular.Tower.Defs
import ZilberPink.Modular.Tower.Statement
import ZilberPink.Modular.ConvergentSeries.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.MixedModularTorusCount

noncomputable section

open Filter Topology ZilberPinkModular.F

structure Model where
  K : ℕ
  ι : Type
  [fin : Fintype ι]
  [deq : DecidableEq ι]
  L : Type
  Rl : ℕ → (ι → ℂ) → (Fin K → ℂ) → Prop
  Gd : ℕ → (ι → ℤ) → (Fin K → ℂ) → Prop
  R : L → ℕ → (Fin K → ℂ) → MvPolynomial ι ℂ

attribute [instance] Model.fin Model.deq

end

end ZilberPinkModular.MixedModularTorusCount
