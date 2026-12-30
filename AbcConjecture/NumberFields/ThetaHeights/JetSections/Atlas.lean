module
public import AbcConjecture.NumberFields.ThetaHeights.JetSections.Minors

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Section

open MvPolynomial

structure Setting (k : Type) [Field k] where
  Base : Type
  Red : Type
  Chart : Type
  Func : Type
  Form : Type
  Frame : Type
  Coord : Type
  [baseRing : CommRing Base]
  [redRing : CommRing Red]
  [redAlgebra : Algebra k Red]
  [formFintype : Fintype Form]
  [funcFintype : Fintype Func]
  [coordFintype : Fintype Coord]
  [coordDecEq : DecidableEq Coord]
  dim : ℕ
  order : ℕ
  formOrder : ℕ
  rank : ℕ
  red : Base →+* Red
  grade : ℕ → Submodule k Red
  [graded : GradedAlgebra grade]
  frame : Frame → Coord → Base
  jacobian : Frame → Base
  jacobianDegree : ℕ
  jacobian_mem : ∀ f, red (jacobian f) ∈ grade jacobianDegree
  funcDegree : ℤ
  formDegree : ℤ
  volumeDegree : ℤ

attribute [instance] Setting.baseRing Setting.redRing Setting.redAlgebra Setting.formFintype
  Setting.funcFintype Setting.coordFintype Setting.coordDecEq Setting.graded

variable {k : Type} [Field k]

def Setting.weight (𝒮 : Setting k) (p : ℕ) : ℤ :=
  𝒮.rank * 𝒮.funcDegree + (𝒮.dim + 𝒮.rank) * 𝒮.formDegree +
    p * (𝒮.volumeDegree + 𝒮.dim * 𝒮.jacobianDegree)

structure Model (𝒮 : Setting k) (R : Type) [CommRing R] [Algebra k R] where
  LiftBase : Type
  Lift : Type
  Total : Type
  [liftBaseRing : CommRing LiftBase]
  [liftRing : CommRing Lift]
  [totalRing : CommRing Total]
  [baseAlgebra : Algebra 𝒮.Base LiftBase]
  [liftAlgebra : Algebra LiftBase Lift]
  [totalAlgebra : Algebra R Total]
  datum : Datum 𝒮.dim 𝒮.order 𝒮.formOrder 𝒮.Chart LiftBase Lift R Total
  coord : 𝒮.Red →ₐ[k] R
  base_algebraMap : ∀ t, datum.base (algebraMap 𝒮.Base LiftBase t) = coord (𝒮.red t)
  smooth : Algebra.FormallySmooth ℤ LiftBase
  smooth_base : Algebra.FormallySmooth 𝒮.Base LiftBase
  weakFrame : ∀ f, WeakFrame ℤ (fun i => algebraMap 𝒮.Base LiftBase (𝒮.frame f i))
    (algebraMap 𝒮.Base LiftBase (𝒮.jacobian f))
  marking : datum.Marking 𝒮.Func 𝒮.Form
  rankBound : marking.RankBound 𝒮.rank

attribute [instance] Model.liftBaseRing Model.liftRing Model.totalRing Model.baseAlgebra
  Model.liftAlgebra Model.totalAlgebra

structure Model.Restriction {𝒮 : Setting k} {R R' : Type} [CommRing R] [Algebra k R]
    [CommRing R'] [Algebra k R'] (M : Model 𝒮 R) (M' : Model 𝒮 R')
    extends M.datum.Morphism M'.datum where
  onBase_algebraMap : ∀ t, onBase (algebraMap _ _ t) = algebraMap 𝒮.Base M'.LiftBase t
  onCoeff_coord : ∀ a, onCoeff (M.coord a) = M'.coord a
  onCoeff_injective : Function.Injective onCoeff
  compatible : M.marking.Compatible M'.marking toTargetMap 1 1
  det_matrix : matrix.det = 1

structure Model.Scaling {𝒮 : Setting k} {R : Type} [CommRing R] [Algebra k R] (M : Model 𝒮 R)
    (Γ : M.datum.Grading) (t : kˣ) extends M.datum.TargetMap M.datum where
  onRed : 𝒮.Red →ₐ[k] 𝒮.Red
  onRed_apply : ∀ d, ∀ a ∈ 𝒮.grade d, onRed a = (t : k) ^ d • a
  onCoeff_coord : ∀ a, onCoeff (M.coord a) = M.coord (onRed a)
  onFun_red : ∀ d, ∀ v ∈ Γ.degree d,
    onFun (M.datum.red v) = algebraMap k R ((t : k) ^ d) • M.datum.red v
  compatible : M.marking.Compatible M.marking toTargetMap (algebraMap k R (t ^ 𝒮.funcDegree))
    (algebraMap k R (t ^ 𝒮.formDegree))
  det_matrix : matrix.det = algebraMap k R (t ^ 𝒮.volumeDegree)

structure Atlas (𝒮 : Setting k) where
  Gen : Type
  Index : Type
  Loc : Index → Type
  [genRing : CommRing Gen]
  [genNontrivial : Nontrivial Gen]
  [genAlgebra : Algebra k Gen]
  [locRing : ∀ a, CommRing (Loc a)]
  [locAlgebra : ∀ a, Algebra k (Loc a)]
  gen : Model 𝒮 Gen
  loc : ∀ a, Model 𝒮 (Loc a)
  res : ∀ a, (loc a).Restriction gen
  coord_injective : Function.Injective gen.coord
  exists_coord : ∀ z : Gen, (∀ a, ∃ w, (res a).onCoeff w = z) → ∃ w, gen.coord w = z
  isUnit_jacobian : ∀ f, IsUnit (gen.coord (𝒮.red (𝒮.jacobian f)))
  split : ∀ a, (loc a).marking.Split
  grading : gen.datum.Grading
  frame_mem : ∀ f i, algebraMap _ gen.LiftBase (𝒮.frame f i) ∈ grading.baseDegree 1
  scaling : ∀ t, gen.Scaling grading t

attribute [instance] Atlas.genRing Atlas.genNontrivial Atlas.genAlgebra Atlas.locRing
  Atlas.locAlgebra

namespace Atlas

variable {𝒮 : Setting k} (𝒜 : Atlas 𝒮) {A : Type} [CommRing A]

def Covers (x : 𝒮.Red →+* A) : Prop :=
  ∃ s : Set A, Ideal.span s = ⊤ ∧ ∀ c ∈ s, ∃ (a : 𝒜.Index) (y : 𝒜.Loc a →+* Localization.Away c),
    ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w)

end Atlas

end AbcNumberFields.ThetaHeights.Section
