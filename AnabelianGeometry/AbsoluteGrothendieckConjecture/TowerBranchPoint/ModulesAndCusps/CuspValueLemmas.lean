import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.VisiblePoints.CuspClasses.Independence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.AxSenTate

namespace AbsoluteGrothendieck.W82.Md
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_eq_conj_of_mem_cyc {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
    (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (t y : F)
    (hy : y ∈ Cyc (t * e (Multiplicative.ofAdd 1) * t⁻¹)) :
    ∃ b : ℤ_[p], y = t * e (Multiplicative.ofAdd b) * t⁻¹ := by
  let f : Multiplicative ℤ_[p] →* F := (MulAut.conj t).toMonoidHom.comp e
  have hf : Continuous f := by
    show Continuous fun b => t * e b * t⁻¹
    exact (continuous_const.mul he).mul continuous_const
  have hc : IsClosed (f.range : Set F) := by
    rw [MonoidHom.coe_range]
    exact (isCompact_range hf).isClosed
  have hle : Cyc (t * e (Multiplicative.ofAdd 1) * t⁻¹) ≤ f.range :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ⟨Multiplicative.ofAdd 1, rfl⟩) hc
  obtain ⟨b, hb⟩ := hle hy
  exact ⟨Multiplicative.toAdd b, hb.symm⟩

theorem additive_on_subgroup_map_one₂ {F : Type} [Group F] {V : Subgroup F} {w : F → ℂ_[p]}
    (hw : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') : w 1 = 0 := by
  have := hw 1 V.one_mem 1 V.one_mem
  rw [mul_one] at this
  exact left_eq_add.mp this

theorem additive_on_subgroup_map_conj {F : Type} [Group F] {V : Subgroup F} {w : F → ℂ_[p]}
    (hw : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') {a b : F} (ha : a ∈ V) (hb : b ∈ V) :
    w (a * b * a⁻¹) = w b := by
  have h1 := additive_on_subgroup_map_one₂ hw
  have h2 : w a + w a⁻¹ = 0 := by rw [← hw a ha _ (V.inv_mem ha), mul_inv_cancel, h1]
  rw [hw _ (V.mul_mem ha hb) _ (V.inv_mem ha), hw a ha b hb]
  linear_combination h2

theorem additive_on_subgroup_map_pow₂ {F : Type} [Group F] {V : Subgroup F} {w : F → ℂ_[p]}
    (hw : ∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') {y : F} (hy : y ∈ V) (n : ℕ) :
    w (y ^ n) = n * w y := by
  induction n with
  | zero => rw [pow_zero, additive_on_subgroup_map_one₂ hw, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ, hw _ (V.pow_mem hy n) _ hy, ih]
    push_cast
    ring

end
end AbsoluteGrothendieck.W82.Md
