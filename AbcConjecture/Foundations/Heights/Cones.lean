module

public import AbcConjecture.Foundations.HadamardValuedLattices

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

class BoxCone (X : Type*) extends MetricSpace X, Zero X, MulAction ℝ≥0 X where
  box : X → X → X
  ip : X → X → ℝ
  ip_comm : ∀ x y, ip x y = ip y x
  dist_sq : ∀ x y, dist x y ^ 2 = ip x x + ip y y - 2 * ip x y
  zero_smul' : ∀ x : X, (0 : ℝ≥0) • x = 0
  ip_smul : ∀ (t : ℝ≥0) x y, ip (t • x) y = t * ip x y
  inner_add_le_box : ∀ z x y, ip z x + ip z y ≤ ip z (box x y)
  box_comm : ∀ x y, box x y = box y x
  box_zero : ∀ x, box x 0 = x
  smul_box : ∀ (t : ℝ≥0) x y, t • box x y = box (t • x) (t • y)
  box_self : ∀ (s t : ℝ≥0) (x : X), box (s • x) (t • x) = (s + t) • x
  norm_box : ∀ x y, ip (box x y) (box x y) = ip x x + ip y y + 2 * ip x y
  box_lip : ∀ x y y', dist (box x y) (box x y') ≤ dist y y'

export BoxCone (ip)
infixl:65 " ⊞ " => BoxCone.box

noncomputable abbrev nrm {X : Type*} [BoxCone X] (x : X) : ℝ := dist x 0

section HC
variable {Y : Type*} [MetricSpace Y] [HCone Y] [Hadamard Y]
theorem hadamardCone_inner_comm (x y : Y) : HCone.ip x y = HCone.ip y x := HCone.coneInner_comm x y
theorem hc_dist_sq (x y : Y) : dist x y ^ 2 = HCone.ip x x + HCone.ip y y - 2 * HCone.ip x y := by
  rw [HCone.coneInner_self, HCone.coneInner_self, HCone.dist_sq_eq]
theorem hadamardCone_inner_smul_left (t : ℝ≥0) (x y : Y) : HCone.ip (t • x) y = t * HCone.ip x y := HCone.coneInner_smul_left t x y
theorem hc_box_comm (x y : Y) : HCone.box x y = HCone.box y x := HCone.box_comm x y
theorem hc_box_zero (x : Y) : HCone.box x 0 = x := HCone.box_zero x
theorem hc_smul_box (t : ℝ≥0) (x y : Y) : t • HCone.box x y = HCone.box (t • x) (t • y) :=
  HCone.smul_box t x y
theorem hc_box_self (s t : ℝ≥0) (x : Y) : HCone.box (s • x) (t • x) = (s + t) • x :=
  HCone.smul_box_smul s t x
theorem hc_norm_box (x y : Y) : HCone.ip (HCone.box x y) (HCone.box x y) =
    HCone.ip x x + HCone.ip y y + 2 * HCone.ip x y := by
  rw [HCone.coneInner_self, HCone.coneInner_self, HCone.coneInner_self, HCone.nrm_box_sq]
theorem hc_box_lip (x y y' : Y) : dist (HCone.box x y) (HCone.box x y') ≤ dist y y' := by
  simpa only [dist_self, zero_add] using HCone.dist_box x y x y'
end HC

@[reducible] noncomputable def BoxCone.ofSub {Y : Type*} [MetricSpace Y] [HCone Y] [Hadamard Y] (S : Set Y)
    (h0 : (0 : Y) ∈ S) (hs : ∀ (t : ℝ≥0), ∀ x ∈ S, t • x ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, HCone.box x y ∈ S) :
    BoxCone S where
  toMetricSpace := Subtype.metricSpace
  zero := ⟨0, h0⟩
  smul t x := ⟨t • x.1, hs t x.1 x.2⟩
  one_smul x := Subtype.ext (one_smul ℝ≥0 x.1)
  mul_smul s t x := Subtype.ext (mul_smul s t x.1)
  box x y := ⟨HCone.box x.1 y.1, hb _ x.2 _ y.2⟩
  ip x y := HCone.ip x.1 y.1
  ip_comm x y := hadamardCone_inner_comm x.1 y.1
  dist_sq x y := hc_dist_sq x.1 y.1
  zero_smul' x := Subtype.ext (HCone.zero_smul' x.1)
  ip_smul t x y := hadamardCone_inner_smul_left t x.1 y.1
  inner_add_le_box z x y := HCone.coneInner_box_superadditive z.1 x.1 y.1
  box_comm x y := Subtype.ext (hc_box_comm x.1 y.1)
  box_zero x := Subtype.ext (hc_box_zero x.1)
  smul_box t x y := Subtype.ext (hc_smul_box t x.1 y.1)
  box_self s t x := Subtype.ext (hc_box_self s t x.1)
  norm_box x y := hc_norm_box x.1 y.1
  box_lip x y y' := hc_box_lip x.1 y.1 y'.1

namespace BoxCone
variable {X : Type*} [BoxCone X]
@[simp] theorem cone_inner_zero_left (x : X) : ip 0 x = 0 := by
  rw [← zero_smul' x, ip_smul, NNReal.coe_zero, zero_mul]
@[simp] theorem cone_inner_zero_right (x : X) : ip x 0 = 0 := by rw [ip_comm, cone_inner_zero_left]
theorem nrm_sq (x : X) : nrm x ^ 2 = ip x x := by
  rw [dist_sq, cone_inner_zero_right, cone_inner_zero_right, mul_zero, add_zero, sub_zero]
@[simp] theorem smul_zero' (t : ℝ≥0) : t • (0 : X) = 0 := by
  rw [← zero_smul' (0 : X), ← mul_smul, mul_zero]
theorem cone_inner_smul_right (t : ℝ≥0) (x y : X) : ip x (t • y) = t * ip x y := by rw [ip_comm, ip_smul, ip_comm]
theorem cone_inner_eq_polarization (x y : X) : ip x y = (nrm x ^ 2 + nrm y ^ 2 - dist x y ^ 2) / 2 := by
  rw [nrm_sq, nrm_sq, dist_sq]
  ring
theorem continuous_cone_inner : Continuous fun p : X × X => ip p.1 p.2 := by
  simp only [cone_inner_eq_polarization]
  fun_prop
end BoxCone

structure FlatChart (X : Type*) [BoxCone X] (ι : Type*) [Fintype ι] (Γ : ι → ι → ℝ) where
  comb : (ι → ℝ≥0) → X
  comb_add : ∀ a b, comb (a + b) = comb a ⊞ comb b
  comb_smul : ∀ (t : ℝ≥0) a, comb (t • a) = t • comb a
  innerComb : ∀ a b, ip (comb a) (comb b) = ∑ i, ∑ j, (a i : ℝ) * Γ i j * b j

end AbcFoundations.Heights
