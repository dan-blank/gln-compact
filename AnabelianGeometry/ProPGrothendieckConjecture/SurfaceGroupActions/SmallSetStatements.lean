import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OuterActionOfCurve
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ReductionStatementsPart01
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.GaussPoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open Filter MvPolynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.SurfaceActionLimitTower.J AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Classical
open scoped Pointwise Matrix IntermediateField
section
variable (k : Type) {Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ} (t : Fin d → Ω)
def CoordinateIntegralClosure : Subalgebra k Ω := (integralClosure (Algebra.adjoin k (Set.range t)) Ω).restrictScalars k
def tA (i : Fin d) : CoordinateIntegralClosure k t := ⟨t i, isIntegral_algebraMap (x := (⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (Set.range t)))⟩
abbrev RationalPoints₂ : Type := CoordinateIntegralClosure k t →ₐ[k] k
variable {k t}
def tx (x : RationalPoints₂ k t) (i : Fin d) : k := x (tA k t i)
def MovesPointTo₃ (s : Ω → Ω) (σ : k → k) (x y : RationalPoints₂ k t) : Prop := ∀ a b : CoordinateIntegralClosure k t, b.1 = s a → y b = σ (x a)
def sp {n : Type} {m : ℕ} (v : Fin m → n → CoordinateIntegralClosure k t) (x : RationalPoints₂ k t) : Submodule k (n → k) := Submodule.span k (Set.range fun a i => x (v a i))
end
def ForAllUncountableClosedFields (T : ∀ (k : Type) [Field k], ℕ → Prop) : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] [Uncountable k] (d : ℕ), T k d
structure HigherBaseExtension {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) where
  (Ω F : Type)
  [f : Field Ω] [f0 : Field F] [a0 : Algebra F Ω] [a1 : Algebra (Qb p) Ω] [cl : IsAlgClosed Ω] [al : Algebra.IsAlgebraic F Ω]
  d : ℕ
  t : Fin d → Ω
  S : Finset Ω
  π : Z.E →* (Ω ≃ₐ[F] Ω)
  De : RationalPoints₂ (Qb p) t → Subgroup Z.E
  tb : IsTranscendenceBasis (Qb p) t
  con : Continuous π ∧ Function.Surjective π ∧ π.ker = Z.j.range
  gen : (algebraMap F Ω).fieldRange = Subfield.closure (Set.range t ∪ S ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) Ω (algebraMap _ _ c))
  pr : ∀ e c, π e (algebraMap (Qb p) Ω c) = algebraMap _ Ω (Z.pr e c)
  de : ∀ x e, e ∈ De x ↔ MovesPointTo₃ (π e) (Z.pr e) x x
  unr : ∀ x, ∀ e ∈ De x, Z.pr e = 1 → ∃ q, Z.κ e = MulAut.conj q
attribute [instance] HigherBaseExtension.f HigherBaseExtension.f0 HigherBaseExtension.a0 HigherBaseExtension.a1 HigherBaseExtension.cl HigherBaseExtension.al
end ProPGrothendieck.SurfaceActionLimitTower.M
