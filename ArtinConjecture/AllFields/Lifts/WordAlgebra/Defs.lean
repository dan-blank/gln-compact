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

variable (S) in
abbrev HeckeCoefficientIndex₂ : Type := {w : Place p // w ∉ S} × ℕ

section
variable (δ : S.Tor N →ₜ* Γ)

abbrev hk (𝒮 : Set (S.Fam N)) (t : HeckeCoefficientIndex₂ S) : End ((Pa.ch δ).Y 𝒮) := (Pa.ch δ).hecke 𝒮 (F.prime t.1.1) t.2

variable (T) in
def HeckeCohomologyModule [IsCNL B] (x : Pt O Γ B) : Mod B (Letter T O Γ) (HeckeCoefficientIndex₂ S) := .of x (levelZetaOperators Pa δ T) (hk Pa δ .univ)

variable (p) in
structure IsCharacterCompletedLocalRing [IsCNL R] (x : Pt O Γ R) : Prop where
  etale : PEtale p x
  ff : FFinite p R
  mem : (p : R) ∈ maximalIdeal R

variable (T) in
structure StandingHypotheses₃ [IsCNL B] (x : Pt O Γ B) : Prop where
  imports : Pa.Imports
  tame : Tame Pa
  ample : S.Ample
  le : S ≤ T
  par : IsPar δ
  st : IsCharacterCompletedLocalRing p x
  chart : InChart δ (x.map (residue B))
end

variable (S) (δ : T.Tor N →ₜ* Γ) (x : Pt O Γ R)

variable {S}

open Classical in
def IsLift (le : S ≤ T) (l : S.LevelClassGroup → Iwasawa O Γ) (l' : T.LevelClassGroup → Iwasawa O Γ) : Prop :=
  ∃ (fr : F.Prime → F.G) (k : S.LevelClassGroup → Iwasawa O Γ), (∀ v ∈ T.primes \ S.primes, v.place.IsFrob F.G (fr v)) ∧ IsLetter k ∧ l' = k ∘ lower le ∧
    l = conv (∏ v ∈ T.primes \ S.primes, ∏ i, (1 - dl O δ v.place (fr v) i • of (Iwasawa O Γ) (S.toCl (fr v)))) k

end ArtinAllFields.GaloisLifts.WordAlgebraLifts
