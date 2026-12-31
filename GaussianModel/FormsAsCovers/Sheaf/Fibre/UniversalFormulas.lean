import GaussianModel.FormsAsCovers.Sheaf.Fibre.Frame

noncomputable section

namespace FormsAsCovers.Sheaf.Fibre

open CategoryTheory Limits RamanujanBound
open NullSerreQuotient (Q)

variable {P C : Type*} [Category P] [Preadditive P] [Category C] [Abelian C] {L : Line P} {W : P ⥤ C} [W.Additive]

def Pole.of (h : ∀ V {Z} (u : _ ⟶ Z), W.map (L.sec (L.τ.obj V) L.x) ≫ u = 0 → W.map (L.sec _ L.y) ≫ u = 0 → u = 0) : Pole L W where
  O := { obj V := cokernel ((L.nat W L.x).app V), map k := cokernel.map _ _ _ _ ((L.nat W L.x).naturality k).symm }
  additive := { }
  p := { app _ := cokernel.π _ }
  zero := by ext; exact cokernel.condition _
  epi _ := coequalizer.π_epi
  desc u z := ⟨_, cokernel.π_desc _ u z⟩
  koszul V := Preadditive.epi_of_cancel_zero _ fun u z => zero_of_epi_comp (cokernel.π ((L.nat W L.x).app (L.τ.obj V))) <|
    h V _ ((cokernel.condition_assoc ..).trans zero_comp) ((Category.assoc ..).symm.trans z)

variable [HasFiniteBiproducts P] [SemiLength C]

variable (Γ : P ⥤ C) [Γ.Additive]

instance : Scales (Formulas.eval Γ Γ) 1 := ⟨fun _ => (one_mul _).symm⟩

end FormsAsCovers.Sheaf.Fibre
