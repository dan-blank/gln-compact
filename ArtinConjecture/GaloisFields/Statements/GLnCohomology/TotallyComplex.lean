import ArtinConjecture.GaloisFields.Statements.GLnCohomology.Defs
import ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
set_option autoImplicit false
open NumberField IsDedekindDomain Filter ArtinSoluble ArtinSoluble.Z Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.GLnCohomologyOccurrence
open ArtinGalois.ZCoh
def kn (π : Form) : NumberFieldOddRank := ⟨π.K, π.f.n, π.odd⟩
def SameRep (π : Form) (g : RamanujanSelberg.Form π.K) : Prop :=
  ∀ᶠ w in cofinite, ∀ a, RamanujanSelberg.Sat w π.f.φ a → RamanujanSelberg.Sat w g.φ a
def FormVec : Prop := ∀ π : Form, ArtinGalois.ZZ.IsOverTotallyComplexField π → ∃ g : RamanujanSelberg.Form π.K, g.n = π.f.n ∧ SameRep π g ∧
  ArtinGalois.Aut.Sph g.φ ∧ RegAlgX (kn π) g π.x ∧
  (∀ s : π.K →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter s g.φ ((π.weights s).val.map fun k : ℤ => (k : ℂ) - π.x)) ∧
  ∀ v : QPlace, π.Unr v → ∃ a, RamanujanSelberg.Sat (π.pl v) g.φ a
def UnrSat : Prop := ∀ (π : Form) (g : RamanujanSelberg.Form π.K) (v : QPlace) (a : Multiset ℂ), ArtinGalois.ZZ.IsOverTotallyComplexField π → g.n = π.f.n →
  SameRep π g → RamanujanSelberg.Sat (π.pl v) g.φ a →
  π.Unr v ∧ π.euler (π.pl v) = ofRoots (a.map (· * ((RamanujanSelberg.q (π.pl v) ^ (-π.x) : ℝ) : ℂ)))
def TotallyComplexOfForm : Prop := ∀ π : Form, ArtinGalois.ZZ.IsOverTotallyComplexField π → IsTotallyComplex π.K
end ArtinGalois.GLnCohomologyOccurrence
