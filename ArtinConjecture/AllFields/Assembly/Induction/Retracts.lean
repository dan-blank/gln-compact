import ArtinConjecture.AllFields.Assembly.NullHomotopy.GroupChains
noncomputable section
open CategoryTheory MonoidalCategory groupHomology IsLocalRing
namespace ArtinAllFields.Top.InductionDescent₂
open HomotopyCayleyHamilton
variable {Λ Λ' Γ : Type} [CommRing Λ] [CommRing Λ'] [Group Γ]

structure AddMap (P : Rep.{0} Λ Γ) (P' : Rep.{0} Λ' Γ) where
  f : P.V →+ P'.V
  eqv : ∀ γ x, f (P.ρ γ x) = P'.ρ γ (f x)

section
variable {P : Rep.{0} Λ Γ} {P' : Rep.{0} Λ' Γ} (a : AddMap P P') (b : AddMap P' P)
def AddMap.ch (i : ℕ) : ((Fin i → Γ) →₀ P.V) →+ (Fin i → Γ) →₀ P'.V := Finsupp.mapRange.addMonoidHom a.f

end

variable {R O : Type} [CommRing R] [CommRing O] {r : R →+* O}

end ArtinAllFields.Top.InductionDescent₂
