module

public import AbcConjecture.NumberFields.Effective.FiltrationSteps.Defs

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace AbcNumberFields.E.Steps
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets HCone ValLat
open AbcFoundations.Heights.Setup (supp)

def NormalTailLipschitz : Prop := ∀ (d b b' : ℝ), 0 < d →
  |normalTail d b - normalTail d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def NormalLawStepLength : Prop := ∀ (L : Type) [RkLat L] (y : Fil L) (v : ℝ≥0), 0 < v →
  y.law = ProbabilityTheory.gaussianReal 0 v → ∀ c : ℝ, val (y.step c) = normalTail (Real.sqrt v) c

def NearNormalSteps : Prop := ∀ (L : Type) [RkLat L] (x w : Fil L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.law = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
  d1 (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def NearNormalStepsModPrime : Prop := ∀ (A : Arith) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.law = ProbabilityTheory.gaussianReal 0 v → dist (A.reduceFiltration P y) w ≤ e →
  d1 (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

end AbcNumberFields.E.Steps

namespace AbcNumberFields.E.Steps

def W1_of : Prop := I1 → W1
def M2_of : Prop := MarkovOverPrimes → I1 → W1 → M2
def R2_of : Prop := R1 → R2
def NearNormalStepsOf : Prop := NormalTailLipschitz → NormalLawStepLength → NearNormalSteps
def NearNormalStepsModPrimeOf : Prop := NearNormalSteps → NearNormalStepsModPrime
end AbcNumberFields.E.Steps
