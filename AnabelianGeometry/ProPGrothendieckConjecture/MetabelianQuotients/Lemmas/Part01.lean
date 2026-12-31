import AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Main

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {M : Type} [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

variable {M' : Type} [Field M'] [Algebra (RatFunc k) M'] [FiniteDimensional (RatFunc k) M'] [Algebra k M']
  [IsScalarTower k (RatFunc k) M']

theorem dx_algHom_chain_rule (f : M' →ₐ[k] M) (z : M') :
    dx k M (f z) = f (dx k M' z) * dx k M (f (algebraMap (RatFunc k) M' RatFunc.X)) :=
  TowerFormsPoints.chainOfLevels_holds k M' M (f : M' →+* M) (algebraMap k M).fieldRange ⊤ (dx k M)
    ⟨fun a _ b _ => ⟨map_add _ a b, (dx k M).leibniz a b⟩, le_top, by
      rintro _ ⟨c, rfl⟩
      exact (dx k M).map_algebraMap c⟩ (fun c => ⟨c, (f.commutes c).symm⟩) (fun _ => trivial) z

theorem differential_map_X_ne_zero (f : M' →ₐ[k] M) : dx k M (f (algebraMap (RatFunc k) M' RatFunc.X)) ≠ 0 := fun h => by
  obtain ⟨c, hc⟩ := exists_const_of_dx_eq_zero h
  rw [← f.commutes] at hc
  have h1 := dx_algebraMap_ratFunc_X (k := k) (F := M')
  rw [(f : M' →+* M).injective hc, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

end

end ProPGrothendieck.MetabelianQuotients
