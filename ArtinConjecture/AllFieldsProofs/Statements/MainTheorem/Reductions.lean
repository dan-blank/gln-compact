import ArtinConjecture.AllFieldsProofs.Statements.MainTheorem.Defs

set_option autoImplicit false

open scoped NumberField
open NumberField DworkFamily.St
open LocalCorrespondence (lf)

noncomputable section
namespace ArtinAllFieldsProofs.Top

def RankOne : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (ρ : Rep p 1)
    (k : (K →+* Ql p) → Fin 1 → ℤ), IsRep K ρ → RegularReciprocity.St.IsUnramifiedAlmostEverywhere K ρ → IsOrdinaryRegularWeight K ρ k → Belongs ι K ρ

def BaseChange : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ι : Ql p ≃+* ℂ) (L M : Fld) [NumberField L] [NumberField M] (n : ℕ)
    (ρ : Rep p n), GalExt L M → IsPrimePowerDegreeExtension p L M → IsRep L ρ → RegularReciprocity.St.IsUnramifiedAlmostEverywhere L ρ → IrrOpen L ρ → Belongs ι L ρ →
      Belongs ι M ρ

end ArtinAllFieldsProofs.Top
