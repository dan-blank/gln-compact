import Functoriality.Statements.Assembly.LocalGlobal.SymmetricPowerTwists
import Functoriality.Statements.Assembly.LocalGlobal.InductionUniqueness
import Functoriality.Statements.AutomorphicForms.Parameters.SatakeInductionRestriction
import Functoriality.Statements.NumberFields.AdmissibleFields.Models
import Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedRestriction

set_option autoImplicit false
open NumberField LocalCorrespondence LocalCorrespondence.LF
open SymmetricPowerDeduction.Loc (Unr sat)
open scoped Classical

noncomputable section
namespace ArtinGaloisProofs.InducedSatakeParameters

theorem gMod_holds : WeilDeligneDictionary.LocalModelExistence := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds
theorem gex : WeilDeligneDictionary.GEx := WeilDeligneDictionary.gEx WeilDeligneDictionary.flat WeilDeligneDictionary.pIso gMod_holds (WeilDeligneDictionary.gOne WeilDeligneDictionary.indep WeilDeligneDictionary.Fin1.ovFact WeilDeligneDictionary.Fin1.pRes)
theorem globalLocalStatement_holds : WeilDeligneDictionary.GlobalModelLocalCompat :=
  WeilDeligneDictionary.gLoc WeilDeligneDictionary.flat gMod_holds (WeilDeligneDictionary.gOne WeilDeligneDictionary.indep WeilDeligneDictionary.Fin1.ovFact WeilDeligneDictionary.Fin1.pRes) gex WeilDeligneDictionary.Fin1.pSum WeilDeligneDictionary.Fin1.parameterTensorCompat_holds WeilDeligneDictionary.Fin1.pSym
    WeilDeligneDictionary.Fin1.parameterTemperedCompat_holds WeilDeligneDictionary.Fin1.pUnr
theorem gInd_holds : WeilDeligneDictionary.GlobalInductionCompat := WeilDeligneDictionary.gInd gMod_holds WeilDeligneDictionary.indep WeilDeligneDictionary.Fin1.ovFact WeilDeligneDictionary.Fin1.pInd WeilDeligneDictionary.gExt
theorem satake_restriction_holds : WeilDeligneDictionary.GlobalRestrictionCompat := WeilDeligneDictionary.gRes gMod_holds WeilDeligneDictionary.indep WeilDeligneDictionary.Fin1.ovFact WeilDeligneDictionary.Fin1.pRes

theorem ex_par {k : CharactersWithLocalConditions.Fld} [NumberField k] {K : Type} [Field K] [NumberField K] (σ : k ≃+* K) {m : ℕ}
    (V : ∀ w : RamanujanSelberg.Pl K, WD (lf w) m) :
    ∃ φ : ∀ u, WeilDeligneTheory.Par (WeilDeligneTheory.ptV k u), (∀ u, SymmetricPowerDeduction.Loc.parameterDim (φ u) = m) ∧ ∀ w, WeilDeligneDictionary.FinPar σ w (V w) (φ (AutomorphicRepresentationsGL.plE σ w)) := by
  have h : ∀ u, ∃ φ : WeilDeligneTheory.Par (WeilDeligneTheory.ptV k u), SymmetricPowerDeduction.Loc.parameterDim φ = m ∧
      ∀ w (e : AutomorphicRepresentationsGL.plE σ w = u), WeilDeligneDictionary.FinPar σ w (V w) (Eq.rec (motive := fun z _ => WeilDeligneTheory.Par (WeilDeligneTheory.ptV k z)) φ e.symm) := fun u => by
    obtain ⟨w, rfl⟩ := (AutomorphicRepresentationsGL.plE σ).surjective u
    obtain ⟨φ, hφ⟩ := ((gex k K σ w m).2 (V w)).1
    refine ⟨φ, (((gex k K σ w m).2 (V w)).2 φ hφ).1, fun w' e => ?_⟩
    obtain rfl := (AutomorphicRepresentationsGL.plE σ).injective e
    exact hφ
  choose φ h1 h2 using h
  exact ⟨φ, h1, fun w => h2 _ w rfl⟩

end ArtinGaloisProofs.InducedSatakeParameters
