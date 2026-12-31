import ForMathlib.CommutativeAlgebra.Localization.HomOn
import ForMathlib.Polynomial.Multivariate.Descent
import ForMathlib.Valuation.Polynomial.Basic

namespace FunctionField

structure PartialMap (K F : Type*) [Field K] where
  domain : Subring K
  toFun : K → F

structure Specialization (K F : Type*) [Field K] [Field F] extends PartialMap K F,
    IsRingHomOn toFun domain

namespace Specialization

variable {K F ι : Type*} [Field K] [Field F] {z : Specialization K F}

instance : CoeFun (Specialization K F) fun _ ↦ K → F := ⟨fun z ↦ z.toFun⟩

@[simp] theorem toFun_one : z 1 = 1 :=
  z.map_one

@[simp] theorem map_zero : z 0 = 0 :=
  z.toIsRingHomOn.map_zero

end Specialization

structure PlaceOver (k K S : Type*) [CommRing k] [Field K] [Field S] [Algebra k K]
    [Algebra k S] where
  ring : ValuationSubring K
  hom : ring →+* S
  hom_eq_zero : ∀ a : ring, hom a = 0 ↔ ring.valuation a < 1
  algebraMap_mem : ∀ c : k, algebraMap k K c ∈ ring
  hom_algebraMap : ∀ c : k, hom ⟨algebraMap k K c, algebraMap_mem c⟩ = algebraMap k S c

namespace PlaceOver

open MvPolynomial

variable {k K S : Type*} [CommRing k] [Field K] [Field S] [Algebra k K] [Algebra k S]
  (φ : PlaceOver k K S) {a b : K}

open Classical in
noncomputable def toSpecialization : Specialization K S where
  domain := φ.ring.toSubring
  toFun a := if ha : a ∈ φ.ring then φ.hom ⟨a, ha⟩ else 0
  toIsRingHomOn := .of_ringHom (A := φ.ring.toSubring) φ.hom fun a ↦ dif_pos a.2

@[simp] theorem mem_domain_toSpecialization : a ∈ φ.toSpecialization.domain ↔ a ∈ φ.ring := Iff.rfl

theorem toSpecialization_of_mem (ha : a ∈ φ.ring) :
    φ.toSpecialization a = φ.hom ⟨a, ha⟩ := dif_pos ha

@[simp] theorem toSpecialization_algebraMap (c : k) :
    φ.toSpecialization (algebraMap k K c) = algebraMap k S c := by
  rw [φ.toSpecialization_of_mem (φ.algebraMap_mem c), φ.hom_algebraMap]

variable {φ}

variable {R ι : Type*} [CommRing R] [Algebra R k] [Algebra R K] [IsScalarTower R k K] {x : ι → K}

end PlaceOver

end FunctionField
