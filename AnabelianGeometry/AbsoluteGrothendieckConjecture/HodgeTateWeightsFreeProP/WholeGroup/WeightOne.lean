import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.SenOperatorForm.IteratedDerivatives
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferenceQuotients.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NormalizedTraces.Main

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.W

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem additive_conj_eq {F : Type} [Group F] {ψ : F → ℂ_[p]} (ha : ∀ u v, ψ (u * v) = ψ u + ψ v)
    (g z : F) : ψ (g * z * g⁻¹) = ψ z := by
  have h1 : ψ 1 = 0 := by
    have := ha 1 1
    rw [mul_one] at this
    linear_combination -this
  have hinv : ψ g⁻¹ = -ψ g := by
    have := ha g⁻¹ g
    rw [inv_mul_cancel, h1] at this
    linear_combination -this
  rw [ha, ha, hinv]
  ring

theorem map_ofAdd_eq_mul_map_ofAdd_one {F : Type} [Group F] [TopologicalSpace F] {ψ : F → ℂ_[p]} (hc : Continuous ψ)
    (ha : ∀ u v, ψ (u * v) = ψ u + ψ v) (e : Multiplicative ℤ_[p] →* F) (he : Continuous e)
    (a : ℤ_[p]) :
    ψ (e (Multiplicative.ofAdd a)) = (rankOneBaseCp p).ι a * ψ (e (Multiplicative.ofAdd 1)) := by
  have h1 : ψ 1 = 0 := by
    have := ha 1 1
    rw [mul_one] at this
    linear_combination -this
  let g : ℤ_[p] → ℂ_[p] := fun a => ψ (e (Multiplicative.ofAdd a))
  have hg : Continuous g := hc.comp (he.comp continuous_ofAdd)
  have hadd : ∀ a b, g (a + b) = g a + g b := fun a b => by
    simp only [g, ofAdd_add, map_mul, ha]
  have heq : g = fun a => (rankOneBaseCp p).ι a * g 1 := by
    refine PadicInt.denseRange_natCast.equalizer hg
      ((rankOneBaseCp p).ι_cont.mul continuous_const) (funext fun n => ?_)
    induction n with
    | zero =>
      simp only [Function.comp_apply, Nat.cast_zero, map_zero, zero_mul, g, ofAdd_zero,
        map_one, h1]
    | succ n ih =>
      simp only [Function.comp_apply] at ih ⊢
      rw [Nat.cast_succ, hadd, ih, map_add, map_one, add_mul, one_mul]
  exact congrFun heq a

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.W
