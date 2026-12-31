module

public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanProperties
public import AbcConjecture.Foundations.Heights.Transfer.HarderNarasimhanInequalities
public import AbcConjecture.Foundations.Places
import AbcConjecture.Foundations.Places.Words

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights
open HCone

def wv (q l : ℕ) : NameSampleSpace → ℕ := fun ω => ω (JetTheory.nm q l)

end AbcFoundations.Heights
