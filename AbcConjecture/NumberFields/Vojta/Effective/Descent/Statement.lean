module
public import AbcConjecture.NumberFields.Vojta.Effective.Defs

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffectiveHeightInequalities.Descent
open AbcVojtaHyperbolicity NumberField MvPolynomial Module

def Cut : Prop := ∀ (ι R F : Type) [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [CharZero F] [Algebra R F]
  (T : Finset ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) (μ : MvPolynomial T R), EtaleAt T ρ x →
  map (algebraMap R F) μ ≠ 0 → aeval (fun t : T => x t) μ = 0 → ∃ (ℓ : List T) (j : T), ℓ.length ≤ μ.totalDegree ∧
    EtaleAt (T.erase j) (Function.update ρ j (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) μ))) x

end AbcNumberFields.V.EffectiveHeightInequalities.Descent
