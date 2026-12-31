import GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Orders
import GaussianModel.SteinbergRankThree.GaussPoints.Cells.NearlyConstant
import GaussianModel.SteinbergRankThree.GaussPoints.Cells.Image
import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.TermOrders
import GaussianModel.SteinbergRankThree.GaussPoints.Place.Basic
import GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.BlockRanks

noncomputable section
namespace SteinbergRankThree.Gauss.Parabolic
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ} (𝓢 : Setting 𝓜 x)

variable (x) in
def shift : G →* x.pairs := x.shift.comp G.toGt

theorem continuous_shift : Continuous (shift x) := .subtype_mk (continuous_const.prodMk continuous_subtype_val) _

abbrev Test := {t : 𝓢.F.Sub Unit × 𝓢.F.Sub Unit // 𝓢.Regular t.1 ∧ ∃ Y, 𝓢.const Y = t.2}

def shares : Set (Test 𝓢 → ℝ) := Set.Icc 0 1 ∩ {z | LipschitzWith 2 z}

def Share : Type := shares 𝓢

instance : TopologicalSpace (Share 𝓢) := inferInstanceAs (TopologicalSpace (shares 𝓢))

instance : T2Space (Share 𝓢) := inferInstanceAs (T2Space (shares 𝓢))

instance : CompactSpace (Share 𝓢) := isCompact_iff_compactSpace.1 (isCompact_Icc.inter_right (isClosed_setOfPred_lipschitzWith 2))

variable {𝓢} {y y' : CMPoint} {φ : x.pairs} {A A' : 𝓢.F.Sub Unit}

def Test.act (φ : x.pairs) (t : Test 𝓢) : Test 𝓢 := ⟨(𝓢.act φ t.1.1, 𝓢.act φ t.1.2), t.2.1.act φ,
  let ⟨_, e⟩ := t.2.2; let ⟨_, j⟩ := (Place.mem_pairs.1 φ.2).2; ⟨_, e ▸ (𝓢.act_const j _).symm⟩⟩

def Test.eval (t : Test 𝓢) : C(Share 𝓢, ℝ) := ⟨fun z => z.1 t, (continuous_apply t).comp continuous_subtype_val⟩

@[ext] theorem Share.ext {z w : Share 𝓢} (h : ∀ t : Test 𝓢, t.eval z = t.eval w) : z = w := Subtype.ext (funext h)

instance : MulAction x.pairs (Share 𝓢) where
  smul φ z := ⟨fun t => z.1 (t.act φ), ⟨fun t => z.2.1.1 (t.act φ), fun t => z.2.1.2 (t.act φ)⟩, .of_dist_le_mul fun a b =>
    (z.2.2.dist_le_mul ..).trans (by simp [Subtype.dist_eq, Prod.dist_eq, Test.act])⟩
  one_smul z := Share.ext fun t => congrArg z.1 (by simp [Test.act, Action.one_apply])
  mul_smul _ _ z := Share.ext fun t => congrArg z.1 (by simp [Test.act, Action.mul_apply])

instance : ContinuousSMul x.pairs (Share 𝓢) := by
  have a := continuous_prod_of_continuous_lipschitzWith (fun a : Test 𝓢 × Share 𝓢 => a.1.eval a.2) 2 (fun t => t.eval.continuous) fun z => z.2.2
  have b (t : Test 𝓢) : Continuous (t.act ·) := .subtype_mk ((𝓢.act.continuous _).prodMk (𝓢.act.continuous _)) _
  exact ⟨continuous_induced_rng.2 (continuous_pi fun t => (a.comp ((b t).prodMap continuous_id) :))⟩

instance : MulAction G (Share 𝓢) := .compHom _ (shift x)

instance : ContinuousSMul G (Share 𝓢) := MulAction.continuousSMul_compHom continuous_shift

def Share.of (z : 𝓢.B.Pt) : Share 𝓢 :=
  ⟨fun t => exc (z.x t.1.2) (z.x t.1.1), ⟨fun _ => exc_nonneg .., fun _ => (excess_le_rk₂ ..).trans (rk_le_one _)⟩, .of_le_add_mul _ fun a b => by
    have h := (z.x.excess_spec_le a.1.2 b.1.2).trans ((excess_le_dist₂ ..).trans (show _ ≤ dist a b from le_max_right ..))
    have k := (z.x.excess_spec_le b.1.1 a.1.1).trans ((excess_le_dist₂ ..).trans (dist_comm a b ▸ show _ ≤ dist b a from le_max_left ..))
    push_cast; linarith [excess_triangle₄ (z.x a.1.2) (z.x b.1.2) (z.x a.1.1), excess_triangle₄ (z.x b.1.2) (z.x b.1.1) (z.x a.1.1)]⟩

instance : Zero (Share 𝓢) := ⟨0, ⟨le_rfl, zero_le_one⟩, LipschitzWith.const' 0⟩

variable (𝓢) in
open Classical in
def share (y : CMPoint) : Share 𝓢 := if x.Fixes y then .of (𝓢.cm y).toPt else 0

end SteinbergRankThree.Gauss.Parabolic
