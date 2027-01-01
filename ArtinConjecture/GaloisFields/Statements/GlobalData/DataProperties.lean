import Mathlib
import ArtinConjecture.GaloisFields.Statements.Automorphy.RamificationBreaks

set_option autoImplicit false

open scoped Classical
open ArtinGalois.Data
open DworkFamily.St (Fld)
open scoped Matrix
noncomputable section
namespace ArtinGalois.BNodes2

def AuxiliaryDataOfLocalClasses : Prop := LemmaB1_1 → CharactersWithLocalConditions.ExtensionWithPrescribedCompletions → ∀ (p : ℕ) [Fact p.Prime] (T T' : Finset ℕ) (Fs : Fld), (∀ l ∈ T, l.Prime) →
  LemmaB2_1 p T T' Fs
end ArtinGalois.BNodes2
