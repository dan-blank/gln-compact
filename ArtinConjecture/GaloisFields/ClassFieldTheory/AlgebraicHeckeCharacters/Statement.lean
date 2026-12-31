import ArtinConjecture.GaloisFields.Families.AxisValues.ShapeStatements
import ArtinConjecture.GaloisFields.GaloisRepresentations.InducedDeterminant.Statement
import ArtinConjecture.GaloisFields.ClassFieldTheory.CharacterFromUnits.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.HeckeCoefficientField
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)

def HeckeCharSatakeParametersAlgebraic : Prop := AutomorphicInputs → ∀ (L : Fld) [NumberField L] [IsTotallyComplex L] (χ : RamanujanSelberg.G L 1 → ℂ)
  (n : (L →+* ℂ) → ℤ), IsAlmostSphericalCuspForm χ → (∀ e, HasEmbeddingParameter e χ {(2 * n e, 0)}) →
  ∃ E : Subfield ℂ, FiniteDimensional ℚ E ∧ ∀ (w : RamanujanSelberg.Pl L) (a : Multiset ℂ), SatAt w χ a → ∀ z ∈ a, z ∈ E

def N_join : Prop := ArtinGalois.Fam.GaloisReciprocityTransfer.CompositumCMStructure → HeckeCharSatakeParametersAlgebraic → ArtinGalois.Fam.InducedDetHeckeCharacter.RankOneUnramifiedCompatibility → ArtinGalois.Fam.BlockValuations.NField
end ArtinGalois.Fam.HeckeCoefficientField
