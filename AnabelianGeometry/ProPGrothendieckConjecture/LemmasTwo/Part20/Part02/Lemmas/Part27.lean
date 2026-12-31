import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.ProPKernel
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.LocalExpansion.Main

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {X : ClosedCurveField p} {A A₂ U : CurveWithCusps X} {e e₁ e₂ : X.Au → ℤ_[p]}
theorem hz_of_zo {η : ℕ → Qb p} {d : SheetWithZero 2 X} (hη : IsCompatibleRootsOfUnity₃ 2 η) (z : IsSimpleZeroOffCusps A e d) : A.IsPadicClass p e := (z.1 η hη).2.2.1.2.2.1
theorem hz_apply_pow (h : A.IsPadicClass p e) {s} (m : s ∈ A.J) (k : ℕ) : e (s ^ k) = k * e s := by
  induction k with
  | zero =>
    have := h.1 1 A.J.one_mem 1 A.J.one_mem
    rw [mul_one, left_eq_add] at this
    rw [pow_zero, this, Nat.cast_zero, zero_mul]
  | succ k ih => rw [pow_succ, h.1 _ (pow_mem m k) _ m, ih]; push_cast; ring
theorem residue_ne_zero_on_covering (p2 : p ≠ 2) (l : A.IsCoveringWithSameCusps A₂) (h : A.IsPadicClass p e) {j : ℕ} (i : Set.indicator A₂.J e = p ^ j • e₂) {V} (n : ¬ A.Z0 V e) : ¬ A₂.Z0 V e₂ := fun o => n fun s m f => by
  obtain ⟨k, k0, -, a⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero (relIndex_ne_zero_of_Op p2 l.1) m
  have t := congrFun i (s ^ k)
  rw [Set.indicator_of_mem (show s ^ k ∈ (A₂.J : Set X.Au) from a.1), Pi.smul_apply, o _ a.1 (pow_mem (show s ∈ MulAction.stabilizer _ V from f) k), smul_zero, hz_apply_pow h m] at t
  exact (mul_eq_zero.1 t).resolve_left (Nat.cast_ne_zero.2 k0.ne')
theorem level_iff_dvd_primitive_part {j m : ℕ} (jm : j ≤ m) (i : Set.indicator A₂.J e = p ^ j • e₂) (l : U.J ≤ A₂.J) (mU : ∀ u, u ∈ U.J ↔ u ∈ A₂.J ∧ (p : ℤ_[p]) ^ m ∣ e u) (iU : Set.indicator U.J e = p ^ m • e₁) :
    (∀ u, u ∈ U.J ↔ u ∈ A₂.J ∧ (p : ℤ_[p]) ^ (m - j) ∣ e₂ u) ∧ Set.indicator U.J e₂ = p ^ (m - j) • e₁ := by
  have p0 : (p : ℤ_[p]) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have pm : (p : ℤ_[p]) ^ m = p ^ j * p ^ (m - j) := by rw [← pow_add, Nat.add_sub_cancel' jm]
  have a : ∀ u ∈ A₂.J, e u = p ^ j * e₂ u := fun u h => by
    have := congrFun i u
    rwa [Set.indicator_of_mem (show u ∈ (A₂.J : Set X.Au) from h), Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow] at this
  refine ⟨fun u => (mU u).trans (and_congr_right fun h => by rw [a u h, pm, mul_dvd_mul_iff_left p0]), funext fun u => ?_⟩
  have b := congrFun iU u
  rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow] at b ⊢
  by_cases h : u ∈ U.J
  · rw [Set.indicator_of_mem (show u ∈ (U.J : Set X.Au) from h)] at b ⊢
    rw [a u (l h), pm, mul_assoc] at b
    exact mul_left_cancel₀ p0 b
  · rw [Set.indicator_of_notMem (show u ∉ (U.J : Set X.Au) from h)] at b ⊢
    rw [(mul_eq_zero.1 b.symm).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)), mul_zero]
theorem exists_common_covering (p2 : p ≠ 2) {r : ℕ} (B : Fin r → CurveWithCusps X) (h : ∀ i, A.IsCoveringWithSameCusps (B i)) (k : ∀ i, K.ProPQuotientKernel₂ A ≤ (B i).J) : ∃ A₁, A.IsCoveringWithSameCusps A₁ ∧ K.ProPQuotientKernel₂ A ≤ A₁.J ∧ ∀ i, (B i).IsCoveringWithSameCusps A₁ := by
  induction r with
  | zero => exact ⟨A, curveWithCusps_le_refl A, sInf_le ⟨(curveWithCusps_le_refl A).1, by rw [Subgroup.subgroupOf_self]; infer_instance, 0, by simp⟩, fun i => i.elim0⟩
  | succ r ih =>
    obtain ⟨A₁, a1, a2, a3⟩ := ih (fun i => B i.castSucc) (fun i => h _) fun i => k _
    obtain ⟨A₂, l, e⟩ := exists_level_group_eq_of_op p2 (op_inf_group_of_le a1 (h (Fin.last r)).1)
    have a := K.k_tr a1 l
    exact ⟨A₂, a, e ▸ le_inf (k _) a2, Fin.lastCases (K.k_le (h _) a (e ▸ inf_le_left)) fun i => K.k_tr (a3 i) l⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
