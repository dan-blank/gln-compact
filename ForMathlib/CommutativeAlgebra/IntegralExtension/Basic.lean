import ForMathlib.CommutativeAlgebra.Generators
import ForMathlib.Curve.Extension.Integral

open Polynomial

theorem IsIntegral.map_of_forall_isIntegral {S A R B : Type*} [CommRing S] [CommRing A]
    [Algebra S A] [CommRing R] [CommRing B] [Algebra R B] {a : A}
    (ha : IsIntegral S a) (φ : A →+* B)
    (base : ∀ s, IsIntegral R (φ (algebraMap S A s))) : IsIntegral R (φ a) :=
  isIntegral_trans _ <| ha.map_of_comp_eq
    ((φ.comp (algebraMap S A)).codRestrict (integralClosure R B) base) φ rfl

theorem IsIntegral.map_of_generators {R A B E : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing E] [Algebra R B] [Algebra A E] {s : Set B} {b : B}
    (hb : IsIntegral (Algebra.adjoin R s) b) (f : B →+* E)
    (constants : ∀ c, IsIntegral A (f (algebraMap R B c)))
    (generators : ∀ a ∈ s, IsIntegral A (f a)) : IsIntegral A (f b) :=
  hb.map_of_forall_isIntegral f fun c ↦
    f.apply_mem_of_mem_adjoin (S := integralClosure A E) c.2 constants generators
