import ArtinConjecture.AllFields.Lifts.LinkedCharacters.Defs
import ArtinConjecture.AllFields.Lifts.Deformations.Defs
noncomputable section
namespace ArtinAllFields.GaloisLifts.DirectSummands
open ArtinSoluble Iwasawa IsLocalRing CyclicPatchedModules
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N n : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] [IsLocalRing R]

variable (p) in
def red (x : ArtinAllFields.Pt O Γ R) (𝔞 : Ideal R) : Ideal R := 𝔞 ⊔ Ideal.span {(p : R)} ⊔ (tors O Γ).map x

structure Sheet (δ : S.Tor N →ₜ* Γ) (x : ArtinAllFields.Pt O Γ R) (𝔞 : Ideal R) : Prop where
  cyc : IsCyc S (x.pull δ) 𝔞
  smooth : IsRegularLocalRing (R ⧸ red p x 𝔞)

end ArtinAllFields.GaloisLifts.DirectSummands
