import ArtinConjecture.AllFields.Monodromy.CharacterPoints
noncomputable section
namespace ArtinAllFields.GaloisLifts.Cut
open ArtinSoluble Iwasawa IsLocalRing Module Function
variable {κ Γ α : Type} [Field κ]

variable (κ) in
def van (X : Set Γ) : Submodule κ (Γ → κ) := .pi X fun _ => ⊥

variable (V : Submodule κ (Γ → κ)) [Module.Finite κ V]

end ArtinAllFields.GaloisLifts.Cut
