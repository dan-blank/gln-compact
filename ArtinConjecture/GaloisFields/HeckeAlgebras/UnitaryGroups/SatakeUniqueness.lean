import ArtinConjecture.GaloisFields.Statements.UnitaryGroups.AutomorphicForms
import Mathlib.RingTheory.Polynomial.Vieta
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory
open scoped NNReal
namespace ArtinGaloisProofs.UnitarySatakeUniqueness
open ArtinGalois.UGrp ArtinGalois.UGrpF

theorem exists_unif {Kp : Type} [Field Kp] [NumberField Kp] (v : RamanujanSelberg.Pl Kp) :
    ∃ ϖ, RamanujanSelberg.Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer Kp
  have e : Valued.v ((π : v.adicCompletion Kp)) = WithZero.exp (-1 : ℤ) := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ]
  have h0 : (π : v.adicCompletion Kp) ≠ 0 := by
    intro h
    rw [h, map_zero] at e
    exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ h0, e⟩

end ArtinGaloisProofs.UnitarySatakeUniqueness
