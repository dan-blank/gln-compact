import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.UnbranchedTower
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PullbackOfForms

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped IntermediateField
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
  {L : Type} [Field L] [Algebra k L] [Algebra F L] [IsScalarTower k F L]

theorem derivation_eq_differential_div_of_apply_eq_one (D : Derivation k L L) {t : F} (ht : D (algebraMap F L t) = 1) (a : F) :
    dx k F t ≠ 0 ∧ D (algebraMap F L a) = algebraMap F L (dx k F a / dx k F t) := by
  set c := D (algebraMap F L (algebraMap (RatFunc k) F RatFunc.X))
  let E : Derivation k F L := D.compAlgebraMap F - (LinearMap.toSpanSingleton F L c).compDer (dx k F)
  have hD : ∀ b : F, E b = D (algebraMap F L b) - algebraMap F L (dx k F b) * c := fun b => by
    simp [E, Algebra.smul_def]
  have hx : dx k F (algebraMap (RatFunc k) F RatFunc.X) = 1 := by
    rw [extendsRatFuncDeriv_dx, ratDeriv_X_eq_one, map_one]
  have h : ∀ b, D (algebraMap F L b) = algebraMap F L (dx k F b) * c := fun b => by
    have := derivation_eq_zero_of_apply_X_eq_zero E (by rw [hD, hx, map_one, one_mul, sub_self]) b
    rwa [hD, sub_eq_zero] at this
  have h1 := h t
  rw [ht] at h1
  have h0 : dx k F t ≠ 0 := fun e => by simp [e] at h1
  refine ⟨h0, ?_⟩
  rw [h a, map_div₀, eq_div_iff ((map_ne_zero _).2 h0), mul_assoc, mul_comm c, ← h1, mul_one]

end

variable {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] (T : BranchedGaloisCover k Q) (N : Subgroup Q)

variable {G : Type} [Group G] (r : Q →* G) {h : ℕ} (ω : Fin h → T.KK)

end ProPGrothendieck.SurfaceActionLimitTower.C
