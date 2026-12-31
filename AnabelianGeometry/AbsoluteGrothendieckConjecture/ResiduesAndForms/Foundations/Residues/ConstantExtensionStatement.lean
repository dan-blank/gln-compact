import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

def constExt (k k' : Type*) [Field k] [Field k'] [Algebra k k'] : RatFunc k →+* RatFunc k' :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap k k'))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap k k').injective))

section ConstExt

variable {k k' : Type*} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k']
  [IsAlgClosed k]
  {F : Type*} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]
  {F' : Type*} [Field F'] [Algebra (RatFunc k') F'] [FiniteDimensional (RatFunc k') F']
  [Algebra k' F'] [IsScalarTower k' (RatFunc k') F']

structure IsConstExt (k k' : Type*) [Field k] [Field k'] [Algebra k k'] {F F' : Type*} [Field F]
    [Field F'] [Algebra (RatFunc k) F] [Algebra k F] [Algebra (RatFunc k') F'] [Algebra k' F']
    (ι : F →+* F') : Prop where
  base : ∀ g : RatFunc k, ι (algebraMap (RatFunc k) F g) = algebraMap (RatFunc k') F' (constExt k k' g)
  const : ∀ c : k, ι (algebraMap k F c) = algebraMap k' F' (algebraMap k k' c)
  deg : Module.finrank (RatFunc k') F' = Module.finrank (RatFunc k) F

def Over (ι : F →+* F') (V' : Place k' F') (V : Place k F) : Prop :=
  V'.1.comap ι = V.1

end ConstExt

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
