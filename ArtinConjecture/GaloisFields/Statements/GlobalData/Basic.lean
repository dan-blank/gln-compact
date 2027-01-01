import Mathlib
import ArtinConjecture.GaloisFields.Statements.Automorphy.RamificationBreaks

set_option autoImplicit false

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Data
open DworkFamily.St (Ind localGaloisSubgroup pullbackToLocalGalois)
noncomputable section
namespace ArtinGalois.BNodes

def ForAllGlobalDataNine (X : ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
    (d7 : I7 d6) (d8 : I8 d7), I9 d8 → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] d1 d2 d3 d4 d5 d6 d7 d8 d9, X p d1 d2 d3 d4 d5 d6 d7 d8 d9
def Lam : Prop := ForAllGlobalDataNine fun _ _ _ _ _ _ _ _ _ _ d9 => LamExists d9
def MultiplicityOneReduction : Prop := ArtinGalois.BEnd.InCycBC → ArtinGalois.BEnd.CyclicWeakAutomorphicInduction → ArtinGalois.BEnd.StrongMultiplicityOneUnitarySums₂ → RegularReciprocity.St.LocalComponentsWellDefined → ArtinGalois.BEnd.LemmaB9_1
end ArtinGalois.BNodes
