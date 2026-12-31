import AbelianVarieties.ThetaFunctions.FieldEmbeddings.FixedElements
import AbelianVarieties.ThetaFunctions.Chow.Products
import AbelianVarieties.ThetaFunctions.Algebraization.PolynomialContinuity
import AbelianVarieties.ThetaFunctions.EmbeddedTorus.Defs
import AbelianVarieties.ThetaFunctions.ThetaSeries.OsgoodLemma

namespace TorusPolarisation.T

open CategoryTheory Matrix MvPolynomial Five AnalyticThetaSeries.K ThetaAlgebraization
variable {k E ι : Type} [Field k] [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [Fintype ι] {e : k →+* ℂ} {Λ : AddSubgroup E} {X : E → ι → ℂ}
set_option linter.unusedSectionVars false
open HomogeneousPolynomialScaling Filter Topology

theorem scalar_ne_zero_of_tk (h : EmbeddedTorusOver e Λ X) {z : E} {c : ℂ} {y : ι → ℂ} (k : X z = c • y) : c ≠ 0 := by
  rintro rfl
  exact h.ne z (k.trans (zero_smul _ _))

theorem EmbeddedTorusOver.dense_torsion_points_mod_lattice (h : EmbeddedTorusOver e Λ X) : Dense {z : E | ∃ n : ℕ, n ≠ 0 ∧ n • z ∈ Λ} := by
  obtain ⟨C, c1, c2⟩ := h.cpt
  obtain ⟨R, hR⟩ := c1.isBounded.exists_norm_le
  refine fun z => Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (R / ε))
  have n0 : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
  obtain ⟨w, w1, w2⟩ := c2 (n • z)
  refine ⟨z - (n : ℝ)⁻¹ • w, ⟨n, by exact_mod_cast n0.ne', ?_⟩, ?_⟩
  · rwa [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ n (_ • w), smul_inv_smul₀ n0.ne']
  · rw [dist_self_sub_right, norm_smul, norm_inv, Real.norm_natCast, inv_mul_lt_iff₀ n0]
    exact (hR w w1).trans_lt ((div_lt_iff₀ hε).1 ((le_max_right _ _).trans_lt hn))

theorem EmbeddedTorusOver.closed (h : EmbeddedTorusOver e Λ X) {y : ι → ℂ} (hy : y ≠ 0) (k : ∀ (p : MvPolynomial ι k) d,
    p.IsHomogeneous d → (∀ z, eval₂ e (X z) p = 0) → eval₂ e y p = 0) :
    ∃ (z : E) (c : ℂ), y = c • X z := by
  have C : Cone Set.univ X := ⟨isOpen_univ, isPreconnected_univ, analytic_of_differentiableOn isOpen_univ h.diff.differentiableOn, fun u _ => h.ne u, by
    obtain ⟨C, c1, c2⟩ := h.cpt
    exact ⟨C, c1, Set.subset_univ _, fun u _ => (c2 u).imp fun w k => ⟨k.1, (h.inj _ _).2 k.2⟩⟩,
    fun u _ => h.embeddedTorusImmersion u⟩
  obtain ⟨B, l, π, -, l2, l3, l4⟩ := exists_parts (σ := ι) e
  refine (C.chow hy fun P hP => ?_).imp fun _ k => k.2
  rw [← sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun d hd => l4 _ _ fun b => ?_
  have q0 := homogeneousComponent_isHomogeneous d P
  have q1 : (π b (homogeneousComponent d P)).IsHomogeneous d :=
    fun m hm => q0 fun c => hm (by rw [l2, c, map_zero])
  refine k _ d q1 fun z => congrFun ((cont e (fun i => (continuous_apply i).comp
    h.diff.continuous) _).ext_on h.dense_torsion_points_mod_lattice continuous_const fun z ⟨n, n0, hn⟩ => ?_) z
  obtain ⟨c, x, hx⟩ := h.alg z n n0 hn
  have : ∑ i ∈ Finset.range (P.totalDegree + 1),
      Polynomial.monomial i (eval (X z) (homogeneousComponent i P)) = 0 :=
    Polynomial.funext fun t => by
      rw [Polynomial.eval_zero, ← hP z trivial t, Polynomial.eval_finsetSum]
      conv_rhs => rw [← sum_homogeneousComponent P, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_monomial, mul_comm]
      exact (scale₂ (RingHom.id ℂ) t _ (homogeneousComponent_isHomogeneous i P)).symm
  have e1 := congrArg (Polynomial.coeff · d) this
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_pos hd,
    Polynomial.coeff_zero] at e1
  have e2 := scale₂ (RingHom.id ℂ) c (fun i => e (x i)) q0
  rw [← hx] at e2
  have e3 : eval (fun i => e (x i)) (homogeneousComponent d P) = 0 :=
    (mul_eq_zero.1 (e2.symm.trans e1)).resolve_left (pow_ne_zero _ (scalar_ne_zero_of_tk h hx))
  change eval₂ e (X z) _ = 0
  rw [hx, scale₂ e c _ q1, ev_map, l3, e3, map_zero, map_zero, mul_zero]

end TorusPolarisation.T
