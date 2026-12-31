import ArtinConjecture.AllFields.PatchedComplexes.Points.InitialPointDefs
import ArtinConjecture.AllFields.Monodromy.AmpleLevels
noncomputable section
namespace ArtinAllFields.GaloisLifts
open CategoryTheory ArtinSoluble ArtinSoluble.CA Fld Iwasawa IsLocalRing CyclicPatchedModules RingTheory.Sequence

section Labels
variable {A R α : Type} [CommRing A] [CommRing R] [IsCNL R] (x : A →+* R) {Y : OperatorCalculus.Cx A} (Z : α → (Y ⟶ Y))

abbrev coh (i : ℤ) : OperatorCalculus.Cx A ⥤ ModuleCat.{0} R := (OperatorCalculus.hat x).cx ⋙ HomologicalComplex.homologyFunctor _ _ i

end Labels

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S₀ S : F.Lev} {N m : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] (Pa : Patched E O) (δ : S.Tor N →ₜ* Γ)

variable (O) in
def dl (w : Place p) (g : 𝔾 p) (i : Fin N) : Iwasawa O Γ := of O (δ (S.emb i (S.loc w g)))

variable (S₀ m) in
structure Slots where
  w : Fin m → Place p
  φ : Fin m → F.G
  τ : Fin m → F.G
  χ : Fin m → Fin N → S.LevelClassGroup →ₜ* Γ
  η : Fin m → F.G → ZMod p
  inj : Function.Injective (F.prime ∘ w)
  new : ∀ a, w a ∉ S₀ ∧ (w a).IsFixed
  mem : ∀ u, u ∈ S ↔ u ∈ S₀ ∨ ∃ a, F.prime u = F.prime (w a)
  frob : ∀ a, (w a).IsFrob F.G (φ a)
  tau : ∀ a, (w a).IsTau F.G (τ a)
  big : ∀ a, F.q < orderOf (S.loc (w a) (τ a))
  χ_loc : ∀ a i, χ a i (S.toCl (φ a)) = δ (S.emb i (S.loc (w a) (φ a))) ∧ χ a i (S.toCl (τ a)) = 1
  η_loc : ∀ a, η a ∈ S.homs (ZMod p) ∧ η a (φ a) = 0 ∧ η a (τ a) = 1

namespace Slots
variable {δ} (V : Slots S₀ m δ) (x : Pt O Γ R)

def u (a : Fin m) (i : Fin N) : R := x (dl O δ (V.w a) (V.φ a) i)
def X (a : Fin m) (i : Fin N) : R := x (dl O δ (V.w a) (V.τ a) i) - 1

def _root_.ArtinAllFields.GaloisLifts.table (f : Fin m → Fin N → R) : List R := (List.ofFn fun a => List.ofFn (f a)).flatten

def roots (θ : Fin m → ℕ → R) : List R := table fun a (k : Fin N) => θ a (k + 1) - (∏ i, (1 - Polynomial.C (V.u x a i) * .X)).coeff (k + 1)

variable [IsCNL R]

end Slots

end ArtinAllFields.GaloisLifts
