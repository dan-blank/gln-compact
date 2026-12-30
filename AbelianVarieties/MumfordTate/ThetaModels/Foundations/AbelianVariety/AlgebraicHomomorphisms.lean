import Mathlib.AlgebraicGeometry.SpreadingOut
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.BaseChange
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.AbelianVariety.Exponential
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.LocalQuotients
import Mathlib.Topology.Algebra.Module.Cardinality
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.SymplecticLattices

section

section
open Abc.ComplexTorus Abc.Galois Abc.ThetaFunction
open Matrix CategoryTheory AlgebraicGeometry
noncomputable section
namespace Abc.AbelianVariety.Torus

variable {K M : AlgNumberField} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g : ℕ}

abbrev ComplexPoints (A : Variety K) (e : AlgNumbers →+* ℂ) :=
  ValuedPoint A (e.comp (algebraMap K AlgNumbers))

abbrev conjugation (A : Variety K) {σ : RingAut ℂ} (h : ∀ z ∈ K, σ (e z) = e z) :
    ComplexPoints A e →+ ComplexPoints A e :=
  ValuedPoint.mapRing A (σ : ℂ →+* ℂ) (ringAut_comp_embedding_eq h)

structure IsUniformization (A : Variety K) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (j : RealVector (Fin g) →+ ComplexPoints A e) : Prop where
  dim : varietyDimension A = g
  sg : IsPeriodMatrix Ω
  ker : j.ker ≤ realLattice g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ realLattice g, j (m • l) = 0
  exp : ∃ (U : A.X.left.Opens) (t : Fin g → Γ(A.X.left, U)) (u : _) (N : Matrix (Fin g) (Fin g) ℂ),
    IsExponential t u ∧ N.det ≠ 0 ∧ ∀ a, j a = u (N *ᵥ periodPoint Ω a)

end Abc.AbelianVariety.Torus

end

end

end

section

section
open Abc.Galois Abc.ThetaFunction
open Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace Abc.AbelianVariety.Torus

variable {K F M M' : AlgNumberField} {A : Variety K} {B : Variety F} {e : AlgNumbers →+* ℂ} {ε : ℚ →
    AlgNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
    {j : RealVector (Fin g) →+ ComplexPoints A e}
  {j' : RealVector (Fin g') →+ ComplexPoints B e} {X : ThetaModel M e ε (Fin g)}
    {Y : ThetaModel M' e ε (Fin g')}
  {π : RatVector (Fin g) →+ GeometricPoint A} {π' : RatVector (Fin g') →+ GeometricPoint B}
section
open Limits MonObj

def constantMap {T : Scheme.{0}} (t : T ⟶ Spec (.of AlgNumbers)) (P : GeometricPoint A) :
    Over.mk (t ≫ specMorphism (algebraMap K AlgNumbers)) ⟶ A.X :=
  (Over.homMk t rfl : _ ⟶ specOverBase (algebraMap K AlgNumbers)) ≫ P.toOverHom

private theorem comp_mul_constantMap {T : Scheme.{0}} {t : T ⟶ Spec (.of AlgNumbers)} {R : Type}
    [CommRing R] {c : AlgNumbers →+* R}
    {s : Spec (.of R) ⟶ T} (hs : s ≫ t = specMorphism c) {a}
      (ha : c.comp (algebraMap K AlgNumbers) = a)
    (x : Over.mk (t ≫ specMorphism (algebraMap K AlgNumbers)) ⟶ A.X) {Q : ValuedPoint A a}
      (h : s ≫ x.left = Q.toSchemeHom)
    (P : GeometricPoint A) :
      s ≫ (x * constantMap t P).left = (Q + ValuedPoint.mapRing A c ha P).toSchemeHom := by
  have := MonObj.comp_mul (homOverBase t ha s hs) x (constantMap t P)
  rw [show homOverBase t ha s hs ≫ x = Q.toOverHom from Over.OverMorphism.ext h,
    show homOverBase t ha s hs ≫ constantMap t P = (ValuedPoint.mapRing A c ha P).toOverHom
      from Over.OverMorphism.ext
      ((Category.assoc s t P.toSchemeHom).symm.trans (congrArg (· ≫ P.toSchemeHom) hs))] at this
  exact congrArg CommaMorphism.left this

def translation (P : GeometricPoint A) : geometricFibre A ⟶ geometricFibre A :=
  pullback.lift ((Over.homMk (pullback.fst _ _) pullback.condition * constantMap
    (pullback.snd _ _) P :
    Over.mk (_ ≫ _) ⟶ A.X).left) (pullback.snd _ _) (Over.w _)

@[reassoc] theorem translation_snd (P : GeometricPoint A) :
    translation P ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem liftPoint_translation {R : Type} [CommRing R] {c : AlgNumbers →+* R} {a}
    (ha : c.comp (algebraMap K AlgNumbers) = a) (Q : ValuedPoint A a) (P : GeometricPoint A) :
    liftPoint c ha Q ≫ translation P = liftPoint c ha (Q + ValuedPoint.mapRing A c ha P) :=
      pullback.hom_ext
  (by rw [Category.assoc, translation, pullback.lift_fst, liftPoint_fst]
      exact comp_mul_constantMap (liftPoint_snd _ _ _) ha _ (liftPoint_fst _ _ _) P)
  (by rw [Category.assoc, translation_snd, liftPoint_snd, liftPoint_snd])

private theorem translation_comp_eq_id {P Q : GeometricPoint A} (h : P + Q = 0) :
    translation P ≫ translation Q = 𝟙 _ := pullback.hom_ext
  (geometricFibre_hom_ext (by
    simp only [Category.assoc, pullback.condition, translation_snd_assoc, Category.id_comp])
    fun R => by
      rw [Category.assoc, liftPoint_translation_assoc, liftPoint_translation_assoc, add_assoc,
        ← map_add, h, map_zero, add_zero,
        Category.id_comp])
  (by rw [Category.assoc, translation_snd, translation_snd, Category.id_comp])

instance (P : GeometricPoint A) : IsIso (translation P) :=
  ⟨translation (-P), translation_comp_eq_id (add_neg_cancel P),
    translation_comp_eq_id (neg_add_cancel P)⟩

end

end Abc.AbelianVariety.Torus

end

end

end
