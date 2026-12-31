import AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaFrames.Defs
import AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.Jets
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Holomorphic.Osgood

open Complex Matrix Filter Topology

namespace MumfordTateTateForms.AH

variable {g : ℕ} {O : Mat ℂ (g + g)} {T H G s φ ψ : (Fin g → ℂ) → ℂ} {U D : Set (Fin g → ℂ)}

theorem analyticOnNhd_of_differentiableAt_isOpen (o : IsOpen U) (h : ∀ z ∈ U, DifferentiableAt ℂ H z) : AnalyticOnNhd ℂ H U :=
  Abc.Holomorphic.analyticOnNhd_of_differentiableOn o fun z hz => (h z hz).differentiableWithinAt

theorem differentiableAt_partialDeriv_of_isOpen (o : IsOpen U) (h : ∀ z ∈ U, DifferentiableAt ℂ H z) (i) :
    ∀ z ∈ U, DifferentiableAt ℂ (pd i H) z := fun z hz =>
  (((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1 : Fin g → ℂ)).analyticAt _).comp
    (analyticOnNhd_of_differentiableAt_isOpen o h z hz).fderiv).differentiableAt

theorem differentiable_partialDeriv (h : Differentiable ℂ H) (i) : Differentiable ℂ (pd i H) := fun z =>
  differentiableAt_partialDeriv_of_isOpen isOpen_univ (fun z _ => h z) i z trivial

variable {d d' M M' : ℕ}

end MumfordTateTateForms.AH
