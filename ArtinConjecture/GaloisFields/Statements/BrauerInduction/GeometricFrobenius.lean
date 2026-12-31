import ArtinConjecture.GaloisFields.Statements.BrauerInduction.Families
import ArtinConjecture.GaloisFields.Statements.BaseChange.InducedCharacter
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
def LocFinF : Prop := ∀ (x : LocalCorrespondence.LF), (∃ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1) → ∀ (m : ℕ) (χ : Fin m → LocalCorrespondence.WD x 1) (V X : LocalCorrespondence.WD x m),
  LocalCorrespondence.WD.IsSum χ 0 V → SmallF V → SmallF X → (∀ μ : x.W →* ℂˣ, IsOpen {w | μ w = 1} → mult V μ = mult X μ) → V.Iso X
end ArtinGalois.AutomorphicHeckeAnalysis
