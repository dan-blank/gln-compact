module

public import AbcConjecture.NumberFields.Effective.FiltrationSteps.NormalIntervals

@[expose] public section

noncomputable section

namespace AbcNumberFields.E.Steps

def StepsLaws : Prop :=
  E1 ∧ E2 ∧ I1 ∧ W1 ∧ MarkovOverPrimes ∧ MarkovFinitePrimeSum ∧ M2 ∧ R1 ∧ R2 ∧ NormalTailLipschitz ∧ NormalLawStepLength ∧ NearNormalSteps ∧ NearNormalStepsModPrime

end AbcNumberFields.E.Steps
