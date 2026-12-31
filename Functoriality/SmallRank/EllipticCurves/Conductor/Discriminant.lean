import Functoriality.SmallRank.EllipticCurves.Conductor.Statement
import Functoriality.SmallRank.EllipticCurves.HasseWeil.FunctionalEquation
import Functoriality.SmallRank.LFunctions.Hecke.FunctionalEquation
import Functoriality.SmallRank.LFunctions.Hecke.GaussianTheta
import Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.FrobeniusRoots
section
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace TotallyRealModularity.ConductorDiscriminantProduct
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
variable {k : Fld} [NumberField k]
theorem q1 (v : Pl k) : (1 : ℝ) < (ptV k v).q := by
  have := (LocalCoefficients.wlf.weil.phi (ptV k v)).2.2.1
  exact_mod_cast (by omega : 1 < (ptV k v).q)
theorem finprod_residueCard_rpow_pos₂ (m : Pl k → ℝ) : 0 < ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v :=
  finprod_induction _ one_pos (fun _ _ => mul_pos) fun v => Real.rpow_pos_of_pos (by linarith [q1 v]) _
theorem cpow_q (v : Pl k) (t : ℝ) (s : ℂ) :
    ((ptV k v).q : ℂ) ^ (-((t : ℂ) * s)) = ((((ptV k v).q : ℝ) ^ t : ℝ) : ℂ) ^ (-s) := by
  rw [← mul_neg, ← Complex.ofReal_natCast, Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _)]
theorem m_zero {v : Pl k} {π : Cusp k (Fin 2)} {t : ℝ} (h : HasEpsilonExponent₂ π v t)
    (h1 : ∀ s, epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s = 1) : t = 0 := by
  obtain ⟨c, hc⟩ := h
  have a := (h1 0).symm.trans (hc 0)
  have b := (h1 1).symm.trans (hc 1)
  simp only [mul_zero, neg_zero, Complex.cpow_zero, mul_one] at a
  rw [← a, one_mul, cpow_q v t 1, Complex.cpow_neg_one] at b
  have hq := q1 v
  have : ((ptV k v).q : ℝ) ^ t = 1 := by
    have e : ((((ptV k v).q : ℝ) ^ t : ℝ) : ℂ) = 1 := by
      exact inv_eq_one.1 b.symm
    exact_mod_cast e
  rcases lt_trichotomy t 0 with h | h | h
  · have := Real.rpow_lt_rpow_of_exponent_lt hq h; rw [Real.rpow_zero] at this; linarith
  · exact h
  · have := Real.rpow_lt_rpow_of_exponent_lt hq h; rw [Real.rpow_zero] at this; linarith
theorem eps_m (π : Cusp k (Fin 2)) (ε : Pl k → ℂ → ℂ)
    (hε : ∀ v s, ε v s = epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s) (m : Pl k → ℝ)
    (hm : ∀ v, HasEpsilonExponent₂ π v (m v)) : (Function.support m).Finite ∧
    ∃ C : ℂ, ∀ s, ∏ᶠ v, ε v s = C * (((∏ᶠ v, ((ptV k v).q : ℝ) ^ m v : ℝ)) : ℂ) ^ (-s) := by
  set T := (ArchimedeanFactorCancellation.sph_ev π).toFinset
  have one : ∀ v ∉ T, ∀ s, epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s = 1 := fun v hv s => by
    have h : ¬ ¬ (nPsi (ptV k v) (psi (ptV k v)) = 0 ∧ (π.loc v).Sph) := fun h =>
      hv ((Set.Finite.mem_toFinset _).2 h)
    have h' := not_not.1 h
    exact LocalCoefficients.wlf.eps.unr _ _ _ s (WeilDeligneTheory.psi'.std _).2 h'.1 (ArchimedeanFactorCancellation.unr_of π h'.2)
  have sT : Function.support m ⊆ T := fun v hv => by
    by_contra h
    exact hv (m_zero (hm v) (one v h))
  refine ⟨T.finite_toSet.subset sT, ?_⟩
  choose c hc using hm
  refine ⟨∏ v ∈ T, c v, fun s => ?_⟩
  have e1 : ∏ᶠ v, ε v s = ∏ v ∈ T, ε v s :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra hc'
      exact hv ((hε v s).trans (one v hc' s))
  have e2 : ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v = ∏ v ∈ T, ((ptV k v).q : ℝ) ^ m v :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra hc'
      apply hv
      show ((ptV k v).q : ℝ) ^ m v = 1
      rw [show m v = 0 by by_contra h; exact hc' (sT h), Real.rpow_zero]
  rw [e1, e2]
  simp_rw [hε, hc, cpow_q]
  rw [Finset.prod_mul_distrib]
  congr 1
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (Real.rpow_nonneg (by positivity) _)
        (Finset.prod_nonneg fun v _ => Real.rpow_nonneg (by positivity) _)]
section
open WeilDeligneTheory.F
theorem vol_sq (v : Pl k) : ClassFieldsTheory.H.vol v ^ 2 * ((ptV k v).q : ℝ) ^ (nP v : ℝ) = 1 := by
  have q := ClassFieldsTheory.H.q_pos (ptV k v)
  rw [ClassFieldsTheory.H.vol, (psi'.sd _ _ (psi_good _)).2, ← Real.rpow_natCast, ← Real.rpow_mul q.le, ← Real.rpow_add q]
  simp
theorem residueCard_rpow_eq_inv_vol_sq (v : Pl k) : ((ptV k v).q : ℝ) ^ (nP v : ℝ) = (ClassFieldsTheory.H.vol v ^ 2)⁻¹ := by
  have := vol_sq v
  have h0 : ClassFieldsTheory.H.vol v ^ 2 ≠ 0 := pow_ne_zero _ (ClassFieldsTheory.H.vol_pos).ne'
  exact (eq_inv_of_mul_eq_one_right this)
theorem disc_psi (k : Fld) [NumberField k] :
    ∏ᶠ v : Pl k, ((ptV k v).q : ℝ) ^ (nP v : ℝ) = |(discr k : ℝ)| := by
  have c := ClassFieldsTheory.H.cst_one ClassFieldsTheory.theta k
  have c' : ClassFieldsTheory.H.Cst k = 1 := by exact_mod_cast c
  have hs : (Function.mulSupport fun v : Pl k => ClassFieldsTheory.H.vol v).Finite :=
    (Filter.eventually_cofinite.1 (psi'.ae k)).subset fun v hv h => hv (ClassFieldsTheory.H.vol_one h)
  have hd : 0 < |(discr k : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero k)
  have e : ∏ᶠ v : Pl k, ClassFieldsTheory.H.vol v = (√|(discr k : ℝ)|)⁻¹ := by
    rw [ClassFieldsTheory.H.Cst, inv_eq_one] at c'
    exact eq_inv_of_mul_eq_one_right c'
  simp_rw [residueCard_rpow_eq_inv_vol_sq]
  rw [finprod_inv_distrib, ← finprod_pow hs, e, inv_pow, inv_inv, Real.sq_sqrt hd.le]
end
end TotallyRealModularity.ConductorDiscriminantProduct
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Complex
open AutomorphicRepresentationsGL (Cusp Hecke UC)
open SymmetricPowerDeduction.Loc (ParameterLFactorInv)
noncomputable section
namespace TotallyRealModularity.ConductorDiscriminantProduct
open WeilDeligneTheory
variable {k : Fld} [NumberField k]
theorem add_of {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K} {u : Pl K} (hg : ¬ Good W u)
    (hm : ¬ (minEq W u).HasMultiplicativeReduction (u.adicCompletionIntegers K)) :
    (minEq W u).HasAdditiveReduction (u.adicCompletionIntegers K) := by
  rcases WeierstrassCurve.hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction
    (R := u.adicCompletionIntegers K) (W := minEq W u) with h | h | h
  · exact (hg h).elim
  · exact (hm h).elim
  · exact h
theorem six {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {σ : K ≃+* L} {u : Pl K} {v : Pl L}
    (h : AutomorphicRepresentationsGL.Over σ u v) (h6 : (6 : 𝓞 L) ∉ v.asIdeal) : (6 : 𝓞 K) ∉ u.asIdeal := fun h' =>
  h6 (by have := (h 6).1 h'; rwa [map_ofNat] at this)
theorem two_of_six {K : Type} [Field K] [NumberField K] {u : Pl K} (h : (6 : 𝓞 K) ∉ u.asIdeal) :
    (2 : 𝓞 K) ∉ u.asIdeal := fun h2 => h (by
  have := u.asIdeal.mul_mem_left 3 h2
  rwa [show (3 : 𝓞 K) * 2 = 6 by norm_num] at this)
variable {F : Type} [Field F] [NumberField F]
theorem finite_nP_ne_zero (k : Fld) [NumberField k] : {u : Pl k | nP u ≠ 0}.Finite :=
  Filter.eventually_cofinite.1 (LocalCoefficients.wlf.psi.ae k)
theorem f_supp (σ : k ≃+* F) (mF : Pl F → ℝ) (hs : (Function.support fun u => mF ((AutomorphicRepresentationsGL.plE σ).symm u)).Finite) :
    (Function.support fun v => mF v - 2 * nP (AutomorphicRepresentationsGL.plE σ v)).Finite := by
  refine ((hs.union (finite_nP_ne_zero k)).preimage (AutomorphicRepresentationsGL.plE σ).injective.injOn).subset fun v hv => ?_
  simp only [Function.mem_support, Set.mem_preimage, Set.mem_union, Set.mem_setOf_eq,
    Equiv.symm_apply_apply] at hv ⊢
  by_contra hc
  push Not at hc
  exact hv (by rw [hc.1, hc.2]; simp)
theorem a_eq (σ : k ≃+* F) (mF : Pl F → ℝ) (hs : (Function.support fun u => mF ((AutomorphicRepresentationsGL.plE σ).symm u)).Finite)
    (hq : ∀ v, ((ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℝ) = (q v : ℝ))
    (hd : ∏ᶠ u : Pl k, ((ptV k u).q : ℝ) ^ (nP u : ℝ) = |(discr k : ℝ)|) (hdisc : discr k = discr F) :
    ∏ᶠ u, ((ptV k u).q : ℝ) ^ mF ((AutomorphicRepresentationsGL.plE σ).symm u) =
      ((discr F).natAbs : ℝ) ^ 2 * ∏ᶠ v, (q v : ℝ) ^ (mF v - 2 * nP (AutomorphicRepresentationsGL.plE σ v)) := by
  rw [← finprod_comp_equiv (AutomorphicRepresentationsGL.plE σ)]
  simp only [Equiv.symm_apply_apply]
  have sp : ∀ v, ((ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℝ) ^ mF v = (((ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℝ) ^ (nP (AutomorphicRepresentationsGL.plE σ v) : ℝ)) ^ 2 *
      (q v : ℝ) ^ (mF v - 2 * nP (AutomorphicRepresentationsGL.plE σ v)) := fun v => by
    have h0 : (0 : ℝ) < (ptV k (AutomorphicRepresentationsGL.plE σ v)).q := by linarith [q1 (AutomorphicRepresentationsGL.plE σ v)]
    rw [← hq, ← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]
    congr 1; push_cast; ring
  simp_rw [sp]
  have f1 : (Function.mulSupport fun v => ((ptV k (AutomorphicRepresentationsGL.plE σ v)).q : ℝ) ^ (nP (AutomorphicRepresentationsGL.plE σ v) : ℝ)).Finite :=
    ((finite_nP_ne_zero k).preimage (AutomorphicRepresentationsGL.plE σ).injective.injOn).subset fun v hv => by
      simp only [Function.mem_mulSupport, Set.mem_preimage, Set.mem_setOf_eq] at hv ⊢
      intro h; exact hv (by rw [h]; simp)
  have f2 : (Function.mulSupport fun v => (q v : ℝ) ^ (mF v - 2 * nP (AutomorphicRepresentationsGL.plE σ v))).Finite :=
    (f_supp σ mF hs).subset fun v hv => by
      simp only [Function.mem_mulSupport, Function.mem_support] at hv ⊢
      intro h; exact hv (by rw [h]; simp)
  rw [finprod_mul_distrib (f1.subset (Function.mulSupport_pow _ 2)) f2, ← finprod_pow f1,
    finprod_comp_equiv (AutomorphicRepresentationsGL.plE σ) (f := fun u => ((ptV k u).q : ℝ) ^ (nP u : ℝ)), hd, ← hdisc, sq_abs,
    Nat.cast_natAbs, Int.cast_abs, sq_abs]
end TotallyRealModularity.ConductorDiscriminantProduct
end
end
