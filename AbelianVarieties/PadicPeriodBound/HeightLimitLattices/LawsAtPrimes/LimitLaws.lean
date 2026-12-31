import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LawsAtPrimes.TightnessAndFlats

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ba
open Setup Reg
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}
variable {Z : Zero A S.reg} (B : Bar Z)

abbrev ev (S : Setup R Kd) : S.reg.OperatorFamilyAtPrimes := fun j P => evM (S.T j) (ptM (Kbar P))
abbrev limitLawOperatorFamily (S : Setup R Kd) : S.reg.OperatorFamilyAtPrimes := fun j P => (evM (S.T j) (ptM (Kbar P)))⁻¹
theorem isUnitAtPrimes_mul {t t' : S.reg.OperatorFamilyAtPrimes} (h : UnB t) (h' : UnB t') : UnB (t * t') :=
  (h.and h').mono fun _ a P => (a.1 P).mul (a.2 P)
theorem act1 {t t' : S.reg.OperatorFamilyAtPrimes} (h : UnB t) (h' : UnB t') (x) : B.act 1 t (B.act 1 t' x) = B.act 1 (t * t') x := by
  rw [← B.act_mul _ _ _ _ h h', mul_one]
variable (hu : ∀ j P, IsUnit (ev S j P))
include hu
theorem isUnitAtPrimes_evalInverse : UnB (limitLawOperatorFamily S) := .of_forall fun j P => isUnit_nonsing_inv_iff.2 (hu j P)
theorem evalInverse_mul_eval : limitLawOperatorFamily S * ev S = 1 := funext₂ fun j P => nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (hu j P))
theorem conj {t : S.reg.OperatorFamilyAtPrimes} (ht : UnB t) {x x'} (h : B.act 1 (ev S * t * limitLawOperatorFamily S) x = x') :
    B.act 1 t (B.act 1 (limitLawOperatorFamily S) x) = B.act 1 (limitLawOperatorFamily S) x' := by
  have a := isUnitAtPrimes_evalInverse hu
  rw [← h, act1 B ht a, act1 B a (isUnitAtPrimes_mul (isUnitAtPrimes_mul (.of_forall hu) ht) a), ← mul_assoc, ← mul_assoc, evalInverse_mul_eval hu, one_mul]

variable (hN : MonomialMatrixLimitStatement)
include hN
theorem const (t) (Y : ∀ j, Setoid (S.Hat j)) (ht : UnB t) (h : HasFewClasses S.reg.most (fun i => S.LevelLogScale i.1) fun i => Y i.1) :
    B.act 1 t (ptB B fun i => Y i.1) = ptB B fun i => Y i.1 := by
  have u := isUnitAtPrimes_mul (isUnitAtPrimes_mul (.of_forall hu) ht) (isUnitAtPrimes_evalInverse hu)
  refine conj B hu ht (B.par_near _ _ _ u (tight_of_small hN h) (tight_of_small hN h) fun ε hε => u.mono fun j e P a => ?_)
  exact ((congrArg (ValLat.d1 · _) (directSum_const_map_of_isUnit (M := (A.res P).M) (ι := S.reg.σ j) (e P)
    ((S.sc j • (A.res P).F ((S.ν j).par (Y j))).step a))).trans (ValLat.d1_self _)).trans_le (by positivity)

omit hu hN in
theorem cast_ev {V : Type} (T : ℕ) (F : Type) [CommRing F] : intCastMatrix₂ F (evM T (ptM (V := V) ℤ)) = evM T (ptM F) := by
  ext s e
  simp [intCastMatrix₂, evM, ptM, Finsupp.prod]

theorem red (hT : MonomialMatrixTauStatement) (hP : ∀ j, S.T j ≤ S.P₀ j) (Y : ∀ j, S.σ j → Setoid (S.Hat j))
    (h : ∃ c : ℕ, ∀ j s, Det (S.P₀ j ^ c) ⊤ (Y j s)) :
    ∃ x ∈ Z.K, B.φ.fam (fun _ => x) = ptB B fun i => Y i.1 i.2.2 := by
  obtain ⟨c, h⟩ := h
  let z : ∀ j, S.σ j → A.M.F := fun j s => S.sc j • A.F ((S.ν j).par (Y j s))
  have L := fun j => hN.2.1 _ _ (S.ν j) _ A.toLeveledPartitionPartyModel
  have hz : Reg.Par (R := S.reg) z := ⟨2 * √c, .of_forall fun j s => ⟨⟨_, _, (L j).plus _, rfl⟩, by
    rw [nrm_smul]
    exact sc_le _ (nrm_le (L j) (h j s)) (by rw [Nat.cast_pow, Real.log_pow]; rfl)⟩⟩
  let e : ∀ j, Matrix (S.σ j) (S.σ j) ℤ := fun j => evM (S.T j) (ptM ℤ)
  have u : ∀ j, IsUnit (intCastMatrix₂ ℚ (e j)) := fun j => by
    rw [cast_ev]; exact (hT.2 _ _).unit ℚ fun k a _ => by positivity
  have m : Z.mv 1 (fun j => intCastMatrix₂ ℚ (e j)) (Z.mv 1 (fun j => (intCastMatrix₂ ℚ (e j))⁻¹) (Z.par z)) = Z.par z := by
    rw [← Z.mv_mul _ _ _ _ (.of_forall u) (.of_forall fun j => isUnit_nonsing_inv_iff.2 (u j))]
    exact Z.mv_one _ _ (.of_forall fun j => ⟨mul_one _, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (u j))⟩) _
  have sz : IsInvertibleOfBoundedSize (R := S.reg) (P := fun _ => Unit) fun j _ => e j := ⟨1, .of_forall fun j _ => ⟨fun h0 => ?_, fun a b => ?_⟩⟩
  · have k := (Z.mv_mem 1 e sz _).1 (m ▸ Z.par_mem z hz)
    refine ⟨_, k, ?_⟩
    have ce : (fun j (P : S.Pm j) => intCastMatrix₂ (Kbar P) (e j)) = ev S := funext₂ fun j P => cast_ev _ _
    have f := B.act_fam 1 (fun j _ => e j) (ce ▸ .of_forall hu) _ k _ (Z.par_mem z hz) fun _ => m
    rw [B.par_red z hz] at f
    have r : (fun i : S.reg.PrimePointIndex => A.reduceFiltration i.2.1 (z i.1 i.2.2)) = partitionFamilyAtPrimes A fun i => Y i.1 i.2.2 := funext fun i =>
      (Fil.mapVal_smul _ _ _ _ _).trans (congrArg _ (A.reduceFiltration_F _ ((L _).plus _)))
    rw [r] at f
    change _ = B.act 1 (limitLawOperatorFamily S) (B.par (partitionFamilyAtPrimes A _))
    rw [← f]
    erw [ce]
    rw [act1 B (isUnitAtPrimes_evalInverse hu) (.of_forall hu), evalInverse_mul_eval hu, B.act_one 1 1 (.of_forall fun _ => ⟨rfl, rfl⟩)]
  · have := ((isUnit_iff_isUnit_det _).1 (u j)).ne_zero
    apply this
    have d := (Int.castRingHom ℚ).map_det (e j)
    rw [h0, map_zero] at d
    exact d.symm
  · have p : (1 : ℝ) ≤ S.P₀ j := by have := S.P₀_ge j; exact_mod_cast (by omega)
    have l : |((e j a b : ℤ) : ℝ)| ≤ (S.P₀ j : ℝ) ^ b.1.degree := by
      simp only [e, evM, ptM, Finsupp.prod, Finsupp.degree_apply]
      push_cast
      rw [abs_of_nonneg (by positivity), ← Finset.prod_pow_eq_pow_sum]
      gcongr with v
      exact_mod_cast ((Finsupp.le_degree v a.1).trans a.2).trans (hP j)
    refine l.trans ((pow_le_pow_right₀ p (b.2.trans (Nat.le_succ _))).trans ?_)
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, one_mul]
    exact_mod_cast S.T_le j

end Ba
end HeightLimitLattices
