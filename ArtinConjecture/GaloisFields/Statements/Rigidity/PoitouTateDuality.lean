import ArtinConjecture.GaloisFields.Statements.Rigidity.SelmerVanishing

set_option autoImplicit false

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3
open ArtinSoluble.Main (Cond ImpLarge)
noncomputable section
namespace ArtinGaloisProofs.SelmerVanishingRigidity
variable {p : ℕ} [Fact p.Prime]

def Claims8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7), d8.Claims

def RigidityOfSelmerVanishingClaims : Prop := ∀ C : Cond, ImpLarge C → SeedStep → ForAllGlobalDataTen (fun _ _ _ _ _ _ _ _ _ _ _ d10 => PropB8_2 d10) →
  ArtinGalois.Newton.LemmaB7_1 → ArtinGalois.Newton.LemmaB7_2 → Claims8 → AdjointSelmerVanishes C → LemmaB8_1L C

end ArtinGaloisProofs.SelmerVanishingRigidity
