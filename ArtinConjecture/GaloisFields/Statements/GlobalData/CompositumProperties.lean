import Mathlib
import ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks

set_option autoImplicit false

open scoped Classical Pointwise NumberField
open NumberField DworkFamily.St
open ArtinGalois.Data (LieOverSamePlace Over Cosets stepWeights IsCMSubfield UnrIn I1 I2 I3 I4 I5 I6 I7 I8)
namespace ArtinGalois.BNodes17

def CosAll : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6), ∃ s : Fin p → AbsGaloisRat, Cosets d7.kk d7.frakKCompositumM s
end ArtinGalois.BNodes17
