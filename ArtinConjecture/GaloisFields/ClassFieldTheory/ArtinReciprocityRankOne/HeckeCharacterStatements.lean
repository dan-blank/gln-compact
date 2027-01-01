import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.MultiplicityOneBaseChange
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open NumberField.InfinitePlace.Completion
noncomputable section
namespace ArtinGalois.Fam.F8B_hk2
open LocalCorrespondence (lf)

section vocab
variable {K : Type} [Field K] [NumberField K]
def uF (v : RamanujanSelberg.Pl K) (x : (v.adicCompletion K)ˣ) : (RamanujanSelberg.Ad K)ˣ :=
  GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding (n := 1) v (RamanujanSelberg.blockScalarDiagonal 1 x))
def uC (w : InfinitePlace K) (hw : w.IsComplex) (z : ℂˣ) : (RamanujanSelberg.Ad K)ˣ :=
  GeneralLinearGroup.det (RamanujanSelberg.infinitePlaceEmbedding (n := 1) w (ringEquivComplexOfIsComplex hw) (RamanujanSelberg.blockScalarDiagonal 1 z))
def IsUnitaryHeckeCharacter₆ (c : (RamanujanSelberg.Ad K)ˣ →* Circle) : Prop :=
  Continuous c ∧ ∀ y : Kˣ, c (Units.map (algebraMap K (RamanujanSelberg.Ad K)).toMonoidHom y) = 1
def toG (c : (RamanujanSelberg.Ad K)ˣ →* Circle) (g : RamanujanSelberg.G K 1) : ℂ := (c (GeneralLinearGroup.det g) : ℂ)
def Cen {n : ℕ} (φ : RamanujanSelberg.G K n → ℂ) (c : (RamanujanSelberg.Ad K)ˣ →* Circle) : Prop :=
  ∀ z g, φ (RamanujanSelberg.blockScalarDiagonal n z * g) = (c z : ℂ) * φ g
end vocab

def HeckeCharTrivialOfAlmostAll : Prop := ∀ (K : Type) [Field K] [NumberField K] (c : (RamanujanSelberg.Ad K)ˣ →* Circle), IsUnitaryHeckeCharacter₆ c →
  (∀ᶠ v in cofinite, ∀ x, c (uF v x) = 1) → c = 1

end ArtinGalois.Fam.F8B_hk2
