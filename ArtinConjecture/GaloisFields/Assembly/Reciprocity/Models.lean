import ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystem
import ArtinConjecture.GaloisFields.Statements.GaloisFamilies.Measures
import ArtinConjecture.SolubleLayers.Main.Defs
import ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.GaloisProperties
import ArtinConjecture.SolubleLayers.ZetaCocycles.Statement
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef F0)
open ArtinSoluble.Main
variable {B : Base}
def toReciprocityData (Δ : Data B) : FamilySystemData B := ⟨Δ.d1, Δ.d2, Δ.d3, Δ.d4, Δ.d5, Δ.d6, Δ.d7, Δ.d8, Δ.d9, Δ.d10, Δ.d11, Δ.base, Δ.toC⟩
def Models (Δ : Data B) (Bz : Z.Base B.p) : Prop :=
  (∀ c (G : Ground Δ c), Nonempty (G.Model Bz)) ∧ ∀ c (G : Ground Δ c) (M : G.Model Bz), R.HasRho M.Y
def M_recip : Prop := FIn → SIn → K_ext → K_coord → ∀ (B : Base) (Δ : Data B) (Bz : Z.Base B.p), Models Δ Bz →
  SetEx (toReciprocityData Δ) ∧ Recip (toReciprocityData Δ)
def M_out : Prop := FIn → SIn → K_coord → K_fam → ∀ (B : Base) (Δ : Data B) (Bz : Z.Base B.p) (c : Coef B) (G : Ground Δ c)
  (M : G.Model Bz), Δ.Large c → G.D.F = Δ.d9.F →
  (∀ x : Pt (toReciprocityData Δ), Big (toReciprocityData Δ) x.c → x.D.F = Δ.d9.F → Fixed x) → R.FixedPrimes M.Y
def TopFive : Prop := ∀ (B : Base) (Δ : Data B) (Bz : Z.Base B.p), Models Δ Bz → Five (toReciprocityData Δ) →
  ∀ c, Δ.Large c → ∀ G : Ground Δ c, G.D.F = Δ.d9.F → ∀ M : G.Model Bz, R.FixedPrimes M.Y
def N_TopFive : Prop := FIn → SIn → R0_2 → ConjugateFrobeniusLemma → K_sk → K_ext → K_coord → K_fam → K_ax → CoefficientEnlargement → FamilyBaseChangeExistsUnique → FamilySystemExists →
  K_l1 → K_l2 → K_l3 → K_l4 → K_l5 → K_l6 → K_out → K_top → M_recip → M_out → TopFive

end ArtinGalois.ReciprocityTheoremAssembly
