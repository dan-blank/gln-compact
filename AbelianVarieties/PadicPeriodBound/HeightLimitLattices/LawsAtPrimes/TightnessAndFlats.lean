import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.LawsAtPrimes.SingularPointCount

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ba
open Setup Reg
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}

theorem one_le_logScale₂ (j) : 1 ≤ S.LevelLogScale j := by
  have : (3 : ℝ) ≤ S.P₀ j := by exact_mod_cast S.P₀_ge j
  rw [Setup.LevelLogScale, Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]
theorem levelLogScale_pos (j) : 0 < S.LevelLogScale j := one_pos.trans_le (one_le_logScale₂ j)
theorem sc_eq (j) : (S.sc j : ℝ) = (√(S.LevelLogScale j))⁻¹ := by
  rw [Setup.sc, NNReal.coe_inv, Real.coe_sqrt, Real.coe_toNNReal _ (levelLogScale_pos j).le]
theorem sc_sqrt (j) (x : ℝ) : S.sc j * √x = √(x / S.LevelLogScale j) := by
  rw [sc_eq, Real.sqrt_div' _ (levelLogScale_pos j).le, div_eq_inv_mul]
instance (j k) : NeZero (S.M j k) := ⟨by have := (S.M_ge j k).1; have := S.P₀_ge j; intro h; nlinarith⟩
instance (j) : Nonempty (S.Hat j) := ⟨((0, fun _ => 0), 0, 0)⟩

theorem nrm_le {Ω : Type} [Fintype Ω] {w} {ν : UniformizingLabelling Ω w} {F} [Field F] {W : LeveledPartitionPartyModel F} (h : NameLaws ν W) {m Y}
    (d : Det m ⊤ Y) : nrm (W.F (ν.par Y)) ≤ 2 * √(Real.log m) := by
  rw [nrm, ← h.top]
  refine h.det m _ _ (fun ω => ?_) d
  obtain ⟨s, a, b⟩ := d ω
  obtain ⟨x, hx, -⟩ := b ω trivial
  exact ⟨s, a, fun _ _ => ⟨x, hx, trivial⟩⟩
theorem sc_le (j) {x y C : ℝ} (h : x ≤ 2 * √y) (h' : y ≤ C * S.LevelLogScale j) : S.sc j * x ≤ 2 * √C := by
  have := mul_le_mul_of_nonneg_left h (S.sc j).2
  have := sc_sqrt (S := S) j y
  have := Real.sqrt_le_sqrt ((div_le_iff₀ (levelLogScale_pos j)).2 h')
  simp only [NNReal.val_eq_coe] at *
  linarith

abbrev partitionFamilyAtPrimes (A : Arith) (Y : ∀ i : S.reg.PrimePointIndex, Setoid (S.Hat i.1)) : S.reg.FamilyAtPrimes A :=
  fun i => S.sc i.1 • (A.res i.2.1).F ((S.ν i.1).par (Y i))
variable (hN : MonomialMatrixLimitStatement)
include hN
theorem tight_of {z : S.reg.FamilyAtPrimes A} {C : ℝ} (h : ∀ᶠ i in S.reg.most, nrm (z i) ≤ C)
    (h' : ∀ i, ∃ x : LeveledPartitionParty Name, x.Plus ∧ z i = S.sc i.1 • (A.res i.2.1).F x) : Tight z := fun ε hε => by
  obtain ⟨a, ha⟩ := hN.2.2 C ε hε
  refine ⟨a, h.mono fun i hi => ?_⟩
  obtain ⟨x, p, e⟩ := h' i
  rw [e] at hi ⊢
  exact ha _ _ x _ p hi
theorem tight_of_norm_le {Y : ∀ i : S.reg.PrimePointIndex, Setoid (S.Hat i.1)} {C : ℝ} (h : ∀ᶠ i in S.reg.most, nrm (partitionFamilyAtPrimes A Y i) ≤ C) :
    Tight (partitionFamilyAtPrimes A Y) := tight_of hN h fun i => ⟨_, (hN.2.1 _ _ _ _ (A.res i.2.1)).plus _, rfl⟩
theorem small_norm_bound {Y : ∀ i : S.reg.PrimePointIndex, Setoid (S.Hat i.1)} (h : HasFewClasses S.reg.most (fun i => S.LevelLogScale i.1) Y) :
    ∃ C, ∀ᶠ i in S.reg.most, nrm (partitionFamilyAtPrimes A Y i) ≤ C :=
  let ⟨C, h⟩ := h
  ⟨2 * √C, h.mono fun i ⟨_, a, b⟩ => by rw [nrm_smul]; exact sc_le _ (nrm_le (hN.2.1 _ _ _ _ _) b) a⟩
theorem tight_of_small {Y : ∀ i : S.reg.PrimePointIndex, Setoid (S.Hat i.1)} (h : HasFewClasses S.reg.most (fun i => S.LevelLogScale i.1) Y) : Tight (partitionFamilyAtPrimes A Y) :=
  let ⟨_, h⟩ := small_norm_bound hN h
  tight_of_norm_le hN h
end Ba
end HeightLimitLattices
