import Mathlib
import ZilberPink.ModularCurves.Defs
import ZilberPink.ModularCurves.LocalBranches.Statements
import ZilberPink.ModularCurves.JInvariant.Statements
import ZilberPink.ModularCurves.GeneralField.Statements
import AbelianVarieties.IsogenyEstimate.Statement
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.ZeroEstimate.Statements
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.AuxiliaryFunction.Statements
import AbelianVarieties.IsogenyEstimate.LegendreCurve.ComplexBound
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.LatticeOfPoint
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.LatticeOfCyclicSubgroup
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part01
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Part02
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.Existence
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Uniformisation.WeierstrassParametrisation
import AbelianVarieties.IsogenyEstimate.LegendreCurve.FieldMapOnPoints
import AbelianVarieties.IsogenyEstimate.Assembly.VeluMap
import AbelianVarieties.IsogenyEstimate.Elimination.Shears
import AbelianVarieties.IsogenyEstimate.Multiplicity.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Derivations
import AbelianVarieties.IsogenyEstimate.Assembly.NormalClosureSymmetricSums
import AbelianVarieties.IsogenyEstimate.Velu.VeluHeight
import AbelianVarieties.IsogenyEstimate.Velu.Part02
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.DerivationExtension
import AbelianVarieties.IsogenyEstimate.Lifting.Statements
import AbelianVarieties.IsogenyEstimate.Multiplicity.DeterminantNonvanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.G

open WeierstrassCurve.Affine

noncomputable section

def legendrePointMap₃ (σ : ℂ →+* ℂ) (l : ℂ) :
    (IsogenyEstimate.Leg l).toAffine.Point →+ (IsogenyEstimate.Leg (σ l)).toAffine.Point :=
  Classical.choose (IsogenyEstimate.C.legendre_fieldMap_injective_addHom ℂ ℂ σ l)

theorem legendrePointMap_injective₂ (σ : ℂ →+* ℂ) (l : ℂ) : Function.Injective (legendrePointMap₃ σ l) :=
  (Classical.choose_spec (IsogenyEstimate.C.legendre_fieldMap_injective_addHom ℂ ℂ σ l)).1

theorem legendrePointMap_some₂ (σ : ℂ →+* ℂ) (l x y : ℂ) (h : (IsogenyEstimate.Leg l).toAffine.Nonsingular x y) :
    ∃ h' : (IsogenyEstimate.Leg (σ l)).toAffine.Nonsingular (σ x) (σ y),
      legendrePointMap₃ σ l (.some x y h) = .some (σ x) (σ y) h' :=
  (Classical.choose_spec (IsogenyEstimate.C.legendre_fieldMap_injective_addHom ℂ ℂ σ l)).2 x y h

def psiL (L : PeriodPair) (l z : ℂ) : (IsogenyEstimate.Leg l).toAffine.Point :=
  IsogenyEstimate.TranscendenceArgument.U.weierstrassParametrisation L (IsogenyEstimate.a2 l) (IsogenyEstimate.Leg l) z

def IsLatticeAdjoin (L L' : PeriodPair) (w : ℂ) : Prop :=
  ∀ z : ℂ, z ∈ L'.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice

def G1a : Prop :=
  ∀ (σ : ℂ →+* ℂ) (l : ℂ) (L Ls : PeriodPair),
    IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic L (IsogenyEstimate.a2 l) = IsogenyEstimate.f l → IsogenyEstimate.TranscendenceArgument.shiftedWeierstrassCubic Ls (IsogenyEstimate.a2 (σ l)) = IsogenyEstimate.f (σ l) →
    ∀ (w : ℂ) (N : ℕ), 0 < N → (N : ℂ) * w ∈ L.lattice →
    ∀ L' : PeriodPair, IsLatticeAdjoin L L' w →
    ∀ w'' : ℂ, psiL Ls (σ l) w'' = legendrePointMap₃ σ l (psiL L l w) →
    ∀ L'' : PeriodPair, IsLatticeAdjoin Ls L'' w'' →
      L''.g₂ = σ L'.g₂ ∧ L''.g₃ = σ L'.g₃

def G1b : Prop :=
  ∀ (σ : ℂ →+* ℂ) (N : ℕ) (x y : ℂ), ModRel N x y → ModRel N (σ x) (σ y)

def LegendreParameterDegree : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x ∈ F,
    ∃ l : ℂ, l ≠ 0 ∧ l ≠ 1 ∧ (IsogenyEstimate.Leg l).c₄ ^ 3 / (IsogenyEstimate.Leg l).Δ = x ∧
      ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ l ∈ F' ∧ FiniteDimensional ℚ F' ∧
        Module.finrank ℚ F' ≤ 6 * Module.finrank ℚ F

end

end ZilberPinkModularCurves.G
