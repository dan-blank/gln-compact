module
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.CurveCount.Frame
open Polynomial NumberField Height

section Defs
variable {F : Type} [Field F]

def depressedPolynomial (g : F[X]) : F[X] := taylor (-(g.nextCoeff / (g.natDegree : F))) g

def shapeVector (g : F[X]) : Fin (g.natDegree - 1) → F :=
  fun i => (depressedPolynomial g).coeff (g.natDegree - (i + 2)) ^ (g.natDegree.factorial / (i + 2))

def shapeHeight [NumberField F] (g : F[X]) : ℝ := logHeight (shapeVector g) / (g.natDegree.factorial : ℝ)

def localPoly (f : F[X]) (t : F) : F[X] := C (f.eval t)⁻¹ * (taylor t f).reverse

def pointHeight [NumberField F] (f : F[X]) (t : F) : ℝ := shapeHeight (localPoly f t)

end Defs

end AbcNumberFields.CurveCount.Frame
