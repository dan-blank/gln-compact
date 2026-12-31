import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.JetStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.CrossedHomEvaluation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FoxMatrices
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.TorsionPointEvaluation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.IdentityTheorem

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅ AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo
  MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem isLocallyConstant_of_factors_through {X Y Z : Type} [TopologicalSpace X] {f : X → Y} {g : X → Z}
    (hg : IsLocallyConstant g) (h : ∀ x y, g x = g y → f x = f y) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq] at hg ⊢
  intro x
  filter_upwards [hg x] with y hy using h y x hy

theorem coeff_lc {d : ℕ} {X : Type} [TopologicalSpace X] (G : X → padicIntMvPowerSeries p d)
    (hG : ∀ k, IsLocallyConstant fun x => Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (G x))
    (M : Fin d →₀ ℕ) (n : ℕ) : IsLocallyConstant fun x => PadicInt.toZModPow n (coeff M (G x)) :=
  isLocallyConstant_of_factors_through (hG (n + M.degree)) fun x y hxy => by
    have h := (mem_maximalIdeal_pow_iff_dvd_coeff₂ p (n + M.degree) _).1 (Ideal.Quotient.eq.1 hxy) M
    rw [Nat.add_sub_cancel, map_sub] at h
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton]
    exact h

theorem coeff_single_one_mul₂ {d : ℕ} (f g : padicIntMvPowerSeries p d) (k : Fin d) :
    coeff (Finsupp.single k 1) (f * g) =
      coeff 0 f * coeff (Finsupp.single k 1) g + coeff (Finsupp.single k 1) f * coeff 0 g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

theorem coeff_zero_mul_padicInt_series {d : ℕ} (f g : padicIntMvPowerSeries p d) :
    coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  simp only [coeff_zero_eq_constantCoeff_apply, map_mul]

section Magnus

variable {h : ℕ}

theorem wordSeriesMul_singleton_of_nil_eq_one (x y : List (Fin h) → ℤ_[p]) (hx : x [] = 1) (hy : y [] = 1) (k : Fin h) :
    wordSeriesMul x y [k] = x [k] + y [k] := by
  simp [wordSeriesMul, Finset.sum_range_succ, hx, hy]
  ring

theorem wordSeriesMul_pair_of_nil_eq_one (x y : List (Fin h) → ℤ_[p]) (hx : x [] = 1) (hy : y [] = 1) (k l : Fin h) :
    wordSeriesMul x y [k, l] = x [k, l] + x [k] * y [l] + y [k, l] := by
  simp [wordSeriesMul, Finset.sum_range_succ, hx, hy]
  ring

theorem sum_mul_wordSeriesOnePlusX (F : nonemptyWordLe h 2 → ℤ_[p]) (j : Fin h) :
    ∑ w', F w' * wordSeriesOnePlusX j w'.1 = F ⟨[j], by simp⟩ := by
  rw [Finset.sum_eq_single ⟨[j], by simp⟩]
  · simp [wordSeriesOnePlusX]
  · intro w' _ hne
    have h0 : w'.1 ≠ [] := fun h0 => by
      have := w'.2.1
      rw [h0] at this
      simp at this
    have h1 : w'.1 ≠ [j] := fun h1 => hne (Subtype.ext h1)
    simp [wordSeriesOnePlusX, h0, h1]
  · simp

theorem wordSeriesMul_onePlusX_apply (m j : Fin h) (w : nonemptyWordLe h 2) :
    wordSeriesMul (wordSeriesOnePlusX (R := ℤ_[p]) m) (wordSeriesOnePlusX j) w.1 =
      (if w = ⟨[m], by simp⟩ then 1 else 0) + (if w = ⟨[j], by simp⟩ then 1 else 0) +
        (if w = ⟨[m, j], by simp⟩ then 1 else 0) := by
  obtain ⟨w, h1, h2⟩ := w
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp at h1
  · simp [wordSeriesMul, wordSeriesOnePlusX, Finset.sum_range_succ]
    split_ifs <;> simp_all
  · simp [wordSeriesMul, wordSeriesOnePlusX, Finset.sum_range_succ]
    split_ifs <;> simp_all
  · simp at h2

theorem sum_mul_wordSeriesMul_onePlusX (F : nonemptyWordLe h 2 → ℤ_[p]) (m j : Fin h) :
    ∑ w', F w' * wordSeriesMul (wordSeriesOnePlusX m) (wordSeriesOnePlusX j) w'.1 =
      F ⟨[m], by simp⟩ + F ⟨[j], by simp⟩ + F ⟨[m, j], by simp⟩ := by
  simp only [wordSeriesMul_onePlusX_apply, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

end Magnus

section Fox

variable {d : ℕ} {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {g : Fin d → V}
variable (hg : IsFreeProPBasis p V d g) (μ : F → List (Fin d) → ℤ_[p])
  (hμc : ∀ w, Continuous fun v => μ v w) (hμ0 : ∀ v, μ v [] = 1)
  (hμm : ∀ u v, μ (u * v) = wordSeriesMul (μ u) (μ v)) (hμg : ∀ i, μ (g i : F) = wordSeriesOnePlusX i)
include hg hμc hμ0 hμm hμg

omit hμc hμ0 hμm hμg in
theorem coeff_zero_theta (v : V) : coeff 0 (binomialAbelianization hg v) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, binomialAbelianization_apply, map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_binomialPower_eq_choose]
  simp

theorem mu_lc (w : List (Fin d)) (n : ℕ) :
    IsLocallyConstant fun v : V => PadicInt.toZModPow n (μ (v : F) w) :=
  (isLocallyConstant_toZModPow₃ n).comp_continuous ((hμc w).comp continuous_subtype_val)

theorem magnus_singleton_mul_subgroup (u v : V) (k : Fin d) : μ ((u * v : V) : F) [k] = μ (u : F) [k] + μ (v : F) [k] := by
  rw [Subgroup.coe_mul, hμm, wordSeriesMul_singleton_of_nil_eq_one _ _ (hμ0 _) (hμ0 _)]

theorem coeff_zero_foxDerivative_eq_magnus (v : V) (l : Fin d) : coeff 0 (padicFoxDerivative hg v l) = μ (v : F) [l] := by
  have e1 := hom_eq_sum_mul_padicAbelianization hg (fun v => coeff 0 (padicFoxDerivative hg v l))
    (fun v w => by
      simp only [padicFoxDerivative_crossed, map_add, coeff_zero_mul_padicInt_series, coeff_zero_theta hg, one_mul])
    (fun n => coeff_lc _ (fun k => padicFoxDerivative_lc hg k l) 0 n) v
  have e2 := hom_eq_sum_mul_padicAbelianization hg (fun v : V => μ (v : F) [l])
    (fun u v => magnus_singleton_mul_subgroup hg μ hμc hμ0 hμm hμg u v l)
    (fun n => mu_lc hg μ hμc hμ0 hμm hμg [l] n) v
  rw [e1, e2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [padicFoxDerivative_gen, hμg]
  by_cases hj : l = j
  · subst hj
    simp [wordSeriesOnePlusX]
  · simp [wordSeriesOnePlusX, hj]

theorem coeff_single_theta_eq_magnus (v : V) (k : Fin d) :
    coeff (Finsupp.single k 1) (binomialAbelianization hg v) = μ (v : F) [k] := by
  have e1 := hom_eq_sum_mul_padicAbelianization hg (fun v => coeff (Finsupp.single k 1) (binomialAbelianization hg v))
    (fun v w => by
      simp only [map_mul, coeff_single_one_mul₂, coeff_zero_theta hg, one_mul, mul_one]
      ring)
    (fun n => coeff_lc _ (binomialAbelianization_lc hg) _ n) v
  have e2 := hom_eq_sum_mul_padicAbelianization hg (fun v : V => μ (v : F) [k])
    (fun u v => magnus_singleton_mul_subgroup hg μ hμc hμ0 hμm hμg u v k)
    (fun n => mu_lc hg μ hμc hμ0 hμm hμg [k] n) v
  rw [e1, e2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [binomialAbelianization_gen, hμg]
  by_cases hj : k = j
  · subst hj
    simp [wordSeriesOnePlusX, coeff_X, coeff_one]
  · simp [wordSeriesOnePlusX, hj, coeff_X, coeff_one, Finsupp.single_left_inj]

theorem coeff_single_foxDerivative_eq_magnus (v : V) (k l : Fin d) :
    coeff (Finsupp.single k 1) (padicFoxDerivative hg v l) = μ (v : F) [k, l] := by
  set G : V → ℤ_[p] := fun v => coeff (Finsupp.single k 1) (padicFoxDerivative hg v l) - μ (v : F) [k, l]
    with hG
  have hadd : ∀ u v, G (u * v) = G u + G v := by
    intro u v
    simp only [hG, padicFoxDerivative_crossed, map_add, coeff_single_one_mul₂, coeff_zero_theta hg, one_mul,
      coeff_single_theta_eq_magnus hg μ hμc hμ0 hμm hμg, coeff_zero_foxDerivative_eq_magnus hg μ hμc hμ0 hμm hμg, Subgroup.coe_mul, hμm,
      wordSeriesMul_pair_of_nil_eq_one _ _ (hμ0 _) (hμ0 _)]
    ring
  have hlc : ∀ n, IsLocallyConstant fun v => PadicInt.toZModPow n (G v) := by
    intro n
    have e : (fun v => PadicInt.toZModPow n (G v)) = fun v =>
        PadicInt.toZModPow n (coeff (Finsupp.single k 1) (padicFoxDerivative hg v l)) -
          PadicInt.toZModPow n (μ (v : F) [k, l]) := funext fun v => map_sub _ _ _
    rw [e]
    exact (coeff_lc _ (fun k => padicFoxDerivative_lc hg k l) _ n).comp₂
      (mu_lc hg μ hμc hμ0 hμm hμg [k, l] n) _
  have e1 := hom_eq_sum_mul_padicAbelianization hg G hadd hlc v
  have h0 : ∀ j, G (g j) = 0 := by
    intro j
    simp only [hG, padicFoxDerivative_gen, hμg]
    by_cases hj : l = j
    · subst hj
      simp [wordSeriesOnePlusX, coeff_one]
    · simp [wordSeriesOnePlusX, hj]
  simp only [h0, zero_mul, Finset.sum_const_zero] at e1
  exact sub_eq_zero.1 e1

end Fox

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
