module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Defs
public import AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.Defs
public import AbcConjecture.NumberFields.ThetaHeights.Atlas.Defs
public import AbcConjecture.NumberFields.Preliminaries.Projective.RationalHull

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial AbcNumberFields.Preliminaries₃ AbcNumberFields.Projective TensorProduct

section Shortcuts

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

instance (h : B) : CommRing (away K h) := Subalgebra.toCommRing _
instance (h : B) : Algebra B (away K h) := Subalgebra.algebra _
instance (h : B) : Algebra (away K h) K := Subalgebra.toAlgebra _
instance [CharZero K] : CommRing (rationalHull B K) := Subalgebra.toCommRing _
instance [CharZero K] : Algebra B (rationalHull B K) := Subalgebra.algebra _
instance [CharZero K] : Algebra (rationalHull B K) K := Subalgebra.toAlgebra _
instance (y : ι → K) (c : ι) : CommRing (chart B y c) := Subalgebra.toCommRing _
instance (y : ι → K) (c : ι) : Algebra B (chart B y c) := Subalgebra.algebra _

end Shortcuts

variable {g M : ℕ}



namespace ThetaCone

variable (T : ThetaCone g M)

def toTotalField : T.cone.coordRing →+* TotalField g :=
  Ideal.Quotient.lift T.cone.I ((baseFieldMap g).comp T.ρ) fun G hG => by
    rw [← T.ker_ρ, RingHom.mem_ker] at hG
    exact (congrArg (baseFieldMap g) hG).trans (map_zero _)

instance : Algebra T.cone.coordRing (TotalField g) := T.toTotalField.toAlgebra

def denominator (N : ℕ) (k : Fin T.r) : T.cone.coordRing := T.cone.classOf (C (N : ℤ) * T.ch k)

end ThetaCone

end AbcNumberFields.ThetaHeights
