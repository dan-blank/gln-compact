import ArtinConjecture.AllFields.Lifts.WordAlgebra.AlgebraDefs
import ArtinConjecture.AllFields.Lifts.TamePrimeDefs
import ArtinConjecture.AllFields.Lifts.WordSequenceDefs
noncomputable section
namespace ArtinAllFields.GaloisLifts.WordAlgebraLifts
open CategoryTheory ArtinSoluble ArtinSoluble.CA Iwasawa IsLocalRing CyclicPatchedModules Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T V : F.Lev} {N n : ℕ} {O Γ Γ₀ A A' B R R' R₀ α β : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommGroup Γ₀] [TopologicalSpace Γ₀] [IsFiniteZpModule p Γ₀] [CommRing A] [CommRing A'] [CommRing B]
  [CommRing R] [CommRing R'] [CommRing R₀] (Pa : Patched E O)

def onH [IsCNL R] (x : A →+* R) (Y : OperatorCalculus.Cx A) : End Y →+* ∀ i, Module.End R ((coh x i).obj Y) := RingHom.pi fun i =>
  { toFun f := ((coh x i).map f).hom
    map_one' := congrArg ModuleCat.Hom.hom ((coh x i).map_id Y)
    map_mul' f g := congrArg ModuleCat.Hom.hom ((coh x i).map_comp g f)
    map_zero' := congrArg ModuleCat.Hom.hom ((coh x i).map_zero Y Y)
    map_add' _ _ := congrArg ModuleCat.Hom.hom (coh x i).map_add }

def Mod.of [IsCNL R] (x : A →+* R) {Y : OperatorCalculus.Cx A} (Z : α → End Y) (T : β → End Y) : Mod R α β :=
  ⟨fun i => (coh x i).obj Y, fun a => onH x Y (Z a), fun b => onH x Y (T b)⟩

variable (S) (δ : T.Tor N →ₜ* Γ) (x : Pt O Γ R)

variable {S}

end ArtinAllFields.GaloisLifts.WordAlgebraLifts
