import ArtinConjecture.GaloisFields.Statements.RankinSelberg.LocalRankBound
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.DeepPlaceCyclicExtension

def NormalExt {x z : LocalCorrespondence.LF} (i₀ : LocalCorrespondence.Ext x z) : Prop :=
  ∀ (w' : z.W) (w g : x.W), i₀.Im w' w → ∃ w'' : z.W, i₀.Im w'' (g * w * g⁻¹)

def Compat {x y z : LocalCorrespondence.LF} (j : LocalCorrespondence.Ext x y) (i : LocalCorrespondence.Ext y z) (i₀ : LocalCorrespondence.Ext x z) : Prop :=
  ∀ (w'' : z.W) (w' : y.W) (w : x.W), i.Im w'' w' → j.Im w' w → i₀.Im w'' w

end ArtinGalois.DeepPlaceCyclicExtension
