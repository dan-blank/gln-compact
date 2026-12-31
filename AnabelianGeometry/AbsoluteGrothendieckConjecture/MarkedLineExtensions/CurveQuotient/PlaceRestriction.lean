import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

namespace AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
noncomputable section

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M0 Mf : Type} [Field M0] [Algebra (RatFunc k) M0]
  [FiniteDimensional (RatFunc k) M0] [Algebra k M0] [IsScalarTower k (RatFunc k) M0] [Field Mf]
  [Algebra (RatFunc k) Mf] [FiniteDimensional (RatFunc k) Mf] [Algebra k Mf] [IsScalarTower k (RatFunc k) Mf]
  [Algebra M0 Mf] [FiniteDimensional M0 Mf] [IsScalarTower k M0 Mf]

variable (M0) in
def placeUnder₂ (V : Place k Mf) : Place k M0 :=
  ⟨V.1.comap (algebraMap M0 Mf), fun s => by
    show algebraMap M0 Mf (algebraMap k M0 s) ∈ V.1
    rw [← IsScalarTower.algebraMap_apply]; exact V.2.1 s, by
    obtain ⟨P, hP⟩ := (FunctionFieldAdelesRiemannRoch.fundamentalEquality_holds k M0 Mf).1 V
    rw [hP]; exact P.2.2⟩

variable {H : Subgroup (RingAut Mf)} (hM : ∀ h ∈ H, ∀ z : M0, h (algebraMap M0 Mf z) = algebraMap M0 Mf z)
include hM

end
end
end AbsoluteGrothendieck.LocalLinesDensityOne.CurveQuotient
