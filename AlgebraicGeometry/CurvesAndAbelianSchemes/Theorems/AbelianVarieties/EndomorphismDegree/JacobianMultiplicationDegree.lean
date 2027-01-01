import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianMultiplicationDegreeInvertible
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.EndomorphismDegree.JacobianPolynomialInOneVariable
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_endDegree_nsmul_idPoint_eq_pow


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem solution
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f] (n : ℕ) (hn : 0 < n) :
    L.endDegree (L.nsmul f n RelativeGroupLaw.idPoint) = n ^ (2 * g) := by
  classical
  let : CommGroup (SchemeHomOver f f) := L.pointCommGroup hc f

  have hid : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) RelativeGroupLaw.idPoint =
        L.mul t (NeronModelInfra.schemeHomOverComp x RelativeGroupLaw.idPoint)
          (NeronModelInfra.schemeHomOverComp y RelativeGroupLaw.idPoint) := by
    intro T t x y
    have h : ∀ z : SchemeHomOver t f, NeronModelInfra.schemeHomOverComp z (RelativeGroupLaw.idPoint (f := f)) = z :=
      fun z => Subtype.ext (by simp [NeronModelInfra.schemeHomOverComp_coe, RelativeGroupLaw.idPoint])
    rw [h, h, h]

  have hpow : ∀ m : ℕ, L.nsmul f m RelativeGroupLaw.idPoint = (RelativeGroupLaw.idPoint (f := f)) ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [RelativeGroupLaw.nsmul_succ, pow_succ, ih]; rfl

  obtain ⟨p, -, hp⟩ := GoodReductionJacobian.RelativeGroupLaw.exists_polynomial_eval_eq_endDegree_zpow_mul_of_abelianSchemePropertyBundle
    K f L hc hA g RelativeGroupLaw.idPoint RelativeGroupLaw.idPoint hid hid
  have hp' : ∀ m : ℕ, ((L.endDegree (L.nsmul f (m + 1) RelativeGroupLaw.idPoint) : ℕ) : ℚ) = p.eval ((m : ℕ) : ℚ) := by
    intro m
    have := hp (m : ℤ)
    rw [zpow_natCast, ← pow_succ, ← hpow] at this
    rw [this]; push_cast; rfl

  let q : Polynomial ℚ := (Polynomial.X + 1) ^ (2 * g)
  have hq : ∀ m : ℕ, q.eval ((m : ℕ) : ℚ) = (((m + 1) ^ (2 * g) : ℕ) : ℚ) := by
    intro m; simp [q, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]

  have hagree : ∀ m : ℕ, ((m + 1 : ℕ) : K) ≠ 0 → p.eval ((m : ℕ) : ℚ) = q.eval ((m : ℕ) : ℚ) := by
    intro m hm
    rw [← hp', hq, GoodReductionJacobian.RelativeGroupLaw.endDegree_nsmul_idPoint_eq_pow_of_natCast_ne_zero K f L hc hA g (m + 1) hm]

  have hinf : Set.Infinite {x : ℚ | p.eval x = q.eval x} := by
    by_cases h0 : ringChar K = 0
    · have : CharZero K := by
        have := ringChar.charP K; rw [h0] at this; exact CharP.charP_to_charZero K
      refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => ((j : ℕ) : ℚ)) Nat.cast_injective ?_
      intro j
      exact hagree j (by exact_mod_cast Nat.succ_ne_zero j)
    · refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => ((ringChar K * j : ℕ) : ℚ)) ?_ ?_
      · intro i j hij
        have hij' : ((ringChar K * i : ℕ) : ℚ) = ((ringChar K * j : ℕ) : ℚ) := hij
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) (by exact_mod_cast hij')
      · intro j
        apply hagree
        have : ((ringChar K * j + 1 : ℕ) : K) = 1 := by
          push_cast; rw [ringChar.Nat.cast_ringChar, zero_mul, zero_add]
        rw [this]; exact one_ne_zero
  have hpq : p = q := Polynomial.eq_of_infinite_eval_eq p q hinf

  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos hn).symm⟩
  have := hp' m
  rw [hpq, hq] at this
  exact_mod_cast this
end S_GoodReductionJacobian_RelativeGroupLaw_endDegree_nsmul_idPoint_eq_pow
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.endDegree_nsmul_idPoint_eq_pow
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f] (n : ℕ) (hn : 0 < n) :
    L.endDegree (L.nsmul f n RelativeGroupLaw.idPoint) = n ^ (2 * g) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_endDegree_nsmul_idPoint_eq_pow.solution
end
