import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.LengthThreeStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeDerivation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.FoxMagnusCoordinates
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem padicIntToComplexPadic_eq_algebraMap (z : ℤ_[p]) : padicIntToComplexPadic p z = algebraMap ℚ_[p] ℂ_[p] (z : ℚ_[p]) := by
  have hι : Continuous (algebraMap ℚ_[p] ℂ_[p]) :=
    AddMonoidHomClass.continuous_of_bound (algebraMap ℚ_[p] ℂ_[p]) 1 fun x => by
      rw [one_mul, padicComplex_norm_algebraMap]
  have h := PadicInt.denseRange_natCast.equalizer (rankOneBaseCp p).ι_cont
    (hι.comp continuous_subtype_val) (funext fun n => by
      show (rankOneBaseCp p).ι (n : ℤ_[p]) = algebraMap ℚ_[p] ℂ_[p] ((n : ℤ_[p]) : ℚ_[p])
      simp)
  exact congrFun h z

theorem wordSeriesMul_triple_of_nil_eq_one {h : ℕ} (X Y : List (Fin h) → ℤ_[p]) (hx : X [] = 1) (hy : Y [] = 1)
    (a b c : Fin h) :
    wordSeriesMul X Y [a, b, c] = X [a, b, c] + X [a, b] * Y [c] + X [a] * Y [b, c] + Y [a, b, c] := by
  simp [wordSeriesMul, Finset.sum_range_succ, hx, hy]
  ring

section

variable {V : Type} [Group V] [TopologicalSpace V] {g : ℕ} {gen : Fin g × Fin 2 → V}
  {μ : V → List (Fin (g * 2)) → ℤ_[p]}

theorem magnus_one_lengthThree_eq_zero (hμ : isMagnusSeries p gen μ) :
    (∀ a, μ 1 [a] = 0) ∧ (∀ a b, μ 1 [a, b] = 0) ∧ ∀ a b c, μ 1 [a, b, c] = 0 := by
  have h0 := hμ.2.1
  have e : μ 1 = wordSeriesMul (μ 1) (μ 1) := by rw [← hμ.2.2.1, mul_one]
  have h1 : ∀ a, μ 1 [a] = 0 := by
    intro a
    have := congrFun e [a]
    rw [wordSeriesMul_singleton_of_nil_eq_one _ _ (h0 1) (h0 1)] at this
    linear_combination -this
  have h2 : ∀ a b, μ 1 [a, b] = 0 := by
    intro a b
    have := congrFun e [a, b]
    rw [wordSeriesMul_pair_of_nil_eq_one _ _ (h0 1) (h0 1), h1 a] at this
    linear_combination -this
  refine ⟨h1, h2, fun a b c => ?_⟩
  have := congrFun e [a, b, c]
  rw [wordSeriesMul_triple_of_nil_eq_one _ _ (h0 1) (h0 1), h1 a, h2 a b] at this
  linear_combination -this

theorem magnus_singleton_relator (hμ : isMagnusSeries p gen μ) (j : Fin (g * 2)) : μ (w21_x gen) [j] = 0 := by
  let φ : V →* Multiplicative ℤ_[p] :=
    { toFun := fun v => Multiplicative.ofAdd (μ v [j])
      map_one' := by
        show Multiplicative.ofAdd (μ 1 [j]) = 1
        rw [(magnus_one_lengthThree_eq_zero hμ).1 j]
        rfl
      map_mul' := fun u v => by
        show Multiplicative.ofAdd (μ (u * v) [j]) = Multiplicative.ofAdd (μ u [j]) * Multiplicative.ofAdd (μ v [j])
        rw [hμ.2.2.1, wordSeriesMul_singleton_of_nil_eq_one _ _ (hμ.2.1 u) (hμ.2.1 v)]
        rfl }
  have hφ : φ (w21_x gen) = 1 := by
    rw [w21_x, map_list_prod]
    refine List.prod_eq_one fun c hc => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hv
    show φ (gen (i, 0) * gen (i, 1) * (gen (i, 0))⁻¹ * (gen (i, 1))⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (φ (gen (i, 0))) (φ (gen (i, 1))), mul_inv_cancel_right, mul_inv_cancel]
  have : Multiplicative.ofAdd (μ (w21_x gen) [j]) = Multiplicative.ofAdd 0 := hφ
  exact Multiplicative.ofAdd.injective this

end

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
