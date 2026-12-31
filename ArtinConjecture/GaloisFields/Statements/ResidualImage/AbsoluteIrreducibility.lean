import Mathlib
import ArtinConjecture.GaloisFields.Statements.ResidualImage.ConjugateDistinct

set_option autoImplicit false

open scoped Classical
open ArtinGalois.Data
open DworkFamily.St (Fld AbsGaloisRat Gal Qb Zb Ql cyc)
noncomputable section
namespace ArtinGalois.BNodes19

def ForAllAuxiliaryFieldData (X : ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
    (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8), AuxiliaryFieldDatum d9 → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] d1 d2 d3 d4 d5 d6 d7 d8 d9 d10, X p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10

def AbsolutelyIrreducibleOnRestriction : Prop := ForAllAuxiliaryFieldData fun p _ _ d2 _ _ _ d6 d7 d8 d9 d10 =>
  ∀ c : AbsGaloisRat, d9.IsAdaptedConjugation c → ∀ Pv : Ideal Zb, SmallV d8 Pv → ∀ (dW : ℕ) (a : AbsGaloisRat → Fin dW → ℤ_[p]),
  IsAbelianProPQuotient₂ (d2.k ⊔ d9.F ⊔ d6.M) d7.frakKCompositumM c Pv dW a → ∀ tt : Fin p → AbsGaloisRat, Cosets (d2.k ⊔ d9.F) (d2.k ⊔ d9.F ⊔ d6.M) tt →
  AbsIrr (d9.K ⊔ d10.Ω) (fun g => (d8.r0 g).val) ∧ AbsIrr (d9.K ⊔ d10.Ω) (Vax tt (d2.k ⊔ d9.F ⊔ d6.M) a)
def IrreducibleOfConjugatesDistinct : Prop := ArtinGalois.BNodes18.ConjDistinctR0 → ArtinGalois.BNodes18.ConjDistinctW → AbsolutelyIrreducibleOnRestriction

end ArtinGalois.BNodes19
