import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.InertiaElements

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
open Polynomial AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem ge_inf_neg {O : ValuationSubring Ω} (hK : ∀ c : K, algebraMap K Ω c ∈ O)
    (hX : algebraMap (RatFunc K) Ω RatFunc.X ∉ O) (hne : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) ≠ ⊤) :
    ord (pl O hK hne) (RatFunc.X : RatFunc (AA K Ω)) < 0 := by
  have hXc : (RatFunc.X : RatFunc (AA K Ω)) ∉ O.comap (algebraMap (RatFunc (AA K Ω)) Ω) := by
    rw [ValuationSubring.mem_comap, ge_phi_X]; exact hX
  exact not_le.1 fun h ↦ hXc ((mem_iff_ord (pl O hK hne) _).2 h)

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
