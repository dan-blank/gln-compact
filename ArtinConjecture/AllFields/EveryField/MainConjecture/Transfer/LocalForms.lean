import ArtinConjecture.AllFields.EveryField.MainConjecture.Transfer.Support
import ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import ArtinConjecture.AllFields.EveryField.MainConjecture.XiElement
import ArtinConjecture.AllFields.EveryField.MainConjecture.PositionPart01
import ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
noncomputable section
namespace ArtinAllFields.EF.MC.Tr
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Gal
variable {p : ℕ} [Fact p.Prime] {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {t : Bool}
  {k : PField p} [FiniteDimensional ℚ_[p] k] [HasQuad k]

variable {R G H : Type} [CommRing R] [IsCNL R] [PComplete p R] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {N : Subgroup G}

instance isCNL_integralIwasawaAlgebra : IsCNL (𝕀 R G) := {}

def ps (A : Type) [CommRing A] (φ : G →ₜ* H) : Iwasawa A G →+* Iwasawa A H := (push A φ).toRingHom
instance {A : Type} [CommRing A] [PComplete p A] (φ : G →ₜ* H) : IsLocalHom (ps A φ) := ⟨(isLocalHom_push φ).1⟩

theorem universalTwist_apply_eq_of_mul_onePow {Γ : Type} [Group Γ] (ε : Γ →* ℤ_[p]ˣ) (π : Γ →* G) (x : MatRep Γ ι R) (g i l) :
    universalTwist ε π x g i l = Iwasawa.of _ (π g) * algebraMap R⟦X⟧ (𝕀 R G) (onePow R (unitLog₂ (ε g)) * algebraMap R _ (x g i l)) := rfl

variable {E : ImagQuad p} {B : Base p} {K : Fld E} [B.Over K.G] {j : Blk.Unr p →+* R} {x : MatRep K.G ι R} {T : K.Lev}

end ArtinAllFields.EF.MC.Tr
