import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.PicardGroup
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Galois.AlgebraicNumbers


section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry MonObj

structure Variety (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] Variety.grp Variety.proper Variety.integral
section
variable {F Ω : Type} [Field F] [Field Ω]

instance (A : Variety F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev Variety.Points (A : Variety F) (i : F →+* Ω) : Type :=
  Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ A.X

end

end Abc.AbelianVariety

end

namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry MonObj Limits MonoidalCategory CartesianMonoidalCategory

theorem geometricallyIntegral_of_isSchemeTheoreticallyDominant {F : Type} [Field F] {X Y : Scheme}
    (u : X ⟶ Y) (s : Y ⟶ Spec (.of F))
    [IsSchemeTheoreticallyDominant u] [QuasiCompact u] [GeometricallyIntegral (u ≫ s)] :
    GeometricallyIntegral s := by
  refine ⟨fun K _ y Z a b h => ?_⟩
  have : Flat a := MorphismProperty.of_isPullback h.flip inferInstance
  have : IsIntegral (pullback u a) := GeometricallyIntegral.geometrically_isIntegral y _ _
    ((IsPullback.of_hasPullback u a).paste_vert h)
  have := IsSchemeTheoreticallyDominant.isReduced (pullback.snd u a)
  have h1 := ((IrreducibleSpace.isIrreducible_univ _).image _
    (pullback.snd u a).continuous.continuousOn).closure
  rw [Set.image_univ, (pullback.snd u a).denseRange.closure_eq] at h1
  have : IrreducibleSpace Z := { isPreirreducible_univ := h1.2, toNonempty := ⟨h1.1.some⟩ }
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end Abc.AbelianVariety



section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev specMorphism (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev specOverBase (i : F →+* R) : Over (Spec (.of F)) := Over.mk (specMorphism i)

noncomputable def specHom {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    specOverBase i' ⟶ specOverBase i :=
  Over.homMk (specMorphism ψ) (by
    simp only [Over.mk_hom, specMorphism, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

def ValuedPoint (A : Variety F) (i : F →+* R) : Type := Additive (specOverBase i ⟶ A.X)

open MonObj in
noncomputable instance (A : Variety F) (i : F →+* R) : AddCommGroup (ValuedPoint A i) :=
  inferInstanceAs (AddCommGroup (Additive (specOverBase i ⟶ A.X)))

def ValuedPoint.toOverHom {A : Variety F} {i : F →+* R} (P : ValuedPoint A i) :
    specOverBase i ⟶ A.X := Additive.toMul P

noncomputable def ValuedPoint.toSchemeHom {A : Variety F} {i : F →+* R} (P : ValuedPoint A i) :
    Spec (.of R) ⟶ A.X.left :=
  P.toOverHom.left

theorem ValuedPoint.ext {A : Variety F} {i : F →+* R} {P Q : ValuedPoint A i}
    (h : P.toSchemeHom = Q.toSchemeHom) : P = Q :=
  Over.OverMorphism.ext (f := P.toOverHom) (g := Q.toOverHom) h

noncomputable def ValuedPoint.mapRing (A : Variety F) {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R')
    (h : ψ.comp i = i') : ValuedPoint A i →+ ValuedPoint A i' where
  toFun P := Additive.ofMul (specHom ψ h ≫ P.toOverHom)
  map_zero' := MonObj.comp_one (specHom ψ h)
  map_add' P Q := MonObj.comp_mul (specHom ψ h) P.toOverHom Q.toOverHom

noncomputable def varietyDimension (A : Variety F) : ℕ :=
  ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K F : AlgNumberField}

abbrev GeometricPoint (A : Variety K) : Type := ValuedPoint A (algebraMap K AlgNumbers)

theorem galois_comp_algebraMap (g : AbsGalois K) :
    (g.1 : AlgNumbers →+* AlgNumbers).comp (algebraMap K AlgNumbers) = algebraMap K AlgNumbers :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : Variety K) : DistribMulAction (AbsGalois K) (GeometricPoint A) where
  smul g P := ValuedPoint.mapRing A (g.1 : AlgNumbers →+* AlgNumbers) (galois_comp_algebraMap g) P
  one_smul P := by
    apply ValuedPoint.ext
    show specMorphism (RingHom.id AlgNumbers) ≫ P.toSchemeHom = _
    simp [specMorphism]
  mul_smul g h P := by
    apply ValuedPoint.ext
    show specMorphism ((g.1 : AlgNumbers →+* AlgNumbers).comp (h.1 : AlgNumbers →+* AlgNumbers)) ≫
      P.toSchemeHom =
      specMorphism (g.1 : AlgNumbers →+* AlgNumbers) ≫ specMorphism
        (h.1 : AlgNumbers →+* AlgNumbers) ≫ P.toSchemeHom
    simp [specMorphism]
  smul_zero g := map_zero (ValuedPoint.mapRing A _ (galois_comp_algebraMap g))
  smul_add g := map_add (ValuedPoint.mapRing A _ (galois_comp_algebraMap g))

abbrev Place (K : AlgNumberField) := HeightOneSpectrum (𝓞 K)

structure PlaceAbove (w : Place K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : AlgNumbers →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : AlgNumbers)‖ < 1

attribute [instance] PlaceAbove.prime

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open scoped Polynomial
variable {K F : AlgNumberField}

open Classical in
noncomputable def sectionValue {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure IsExponential {X : Variety F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ ValuedPoint X σ) : Prop where
  surj : Function.Surjective u
  hol : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => sectionValue (u z).toSchemeHom V s)
      {z | ⊤ ≤ (u z).toSchemeHom ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).toSchemeHom ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => sectionValue (u z).toSchemeHom U (t i)) (ContinuousLinearMap.id ℂ
    (I → ℂ)) 0


end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry Limits MonObj

theorem specMap_comp_specMap {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T)
    (f : R →+* S) : specMorphism g ≫ specMorphism f = specMorphism (g.comp f) := by
  simp only [specMorphism, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem toSchemeHom_comp_structure {A : Variety K} {i : K →+* R} (P : ValuedPoint A i) :
    P.toSchemeHom ≫ A.X.hom = specMorphism i :=
  Over.w P.toOverHom

end

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
variable {K F : AlgNumberField}

def TorsionCount : Prop :=
  ∀ (K : AlgNumberField) (X : Variety K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : K →+* Ω) (n : ℕ),
    n ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := ValuedPoint X i) n).ker = n ^ (2 * varietyDimension X)

end Abc.AbelianVariety

end

section
open Abc.Galois
namespace Abc.AbelianVariety

open NumberField IsDedekindDomain

def MultiplicationIsogeny : Prop :=
  ∀ (K : AlgNumberField) (A : Variety K) (n : ℕ), n ≠ 0 →
    Function.Surjective (nsmulAddMonoidHom (α := GeometricPoint A) n) ∧
      Nat.card (nsmulAddMonoidHom (α := GeometricPoint A) n).ker = n ^ (2 * varietyDimension A)

end Abc.AbelianVariety

end
