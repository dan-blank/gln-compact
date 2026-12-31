import ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.ChangeOfRings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx CategoryTheory IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  (C : Ctx F W) {B : Blk n M C.D.K} (𝔫 : NeatLevel p B)

def onSt (𝔯 : Rings p W) (i : StageIndex₂) (a : (Af C.D.K)ˣ → 𝔯.R i.1) : ∀ i' : StageIndex₂, (Af C.D.K)ˣ → 𝔯.R i'.1 := by
  classical exact Function.update (0 : ∀ i' : StageIndex₂, (Af C.D.K)ˣ → 𝔯.R i'.1) i a

def stMu (𝔯 : Rings p W) (δ : Fin n → C.S.H →* (StageRingProduct 𝔯.R)ˣ) (G : Set StageIndex₂) {h : ℕ} {j : ℤ}
    (s : (stageComplex C 𝔯 𝔫 δ).X j →ₗ[StageRingProduct 𝔯.R] (Fin h → StageRingProduct 𝔯.R)) (t : (Fin h → StageRingProduct 𝔯.R) →ₗ[StageRingProduct 𝔯.R] (stageComplex C 𝔯 𝔫 δ).X j)
    (T : F.Lev) (u w : Fin h) (i : StageIndex₂) (a : (Af C.D.K)ˣ → 𝔯.R i.1) : 𝔯.R i.1 := by
  classical exact
    if i ∈ G then (s (((opSt C 𝔯 𝔫 δ (C.D.katz n C.S (C.D.kr C.th) T (onSt C 𝔯 i a))).f j).hom (t (Pi.single w 1))) u i) else 0

end ArtinAllFieldsProofs.StageRingChange
