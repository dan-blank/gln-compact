import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.SymplecticBasic
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.Telescoping
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.Telescoping
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.Majorant
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.ParametersAndSeries
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GaussIntegral
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.RealIwasawa
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.FiniteIwasawaMinors
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.SmoothSeries
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.LevelComparison
import Functoriality.SmallRank.Heights.SymplecticFrames.Defs
import Functoriality.SmallRank.Heights.SymplecticFrames.LocalIntegrality
import Functoriality.SmallRank.Heights.SymplecticFrames.RealPlaces
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.CellReindexing
import Functoriality.SmallRank.Analysis.ExponentialPolynomials.Statement
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.DirichletApproximation
import Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.HeisenbergAction
import Functoriality.SmallRank.Lattices.HeckeHeights.Statement
import Functoriality.SmallRank.Analysis.ExponentialPolynomials.ShiftEquations
import Functoriality.SmallRank.Analysis.ExponentialPolynomials.MellinStrips
import Functoriality.SmallRank.HeckeAlgebras.Congruences.Main
import Functoriality.SmallRank.LFunctions.DirichletSeriesPositivity.Gamma
import Functoriality.SmallRank.Statements.SymplecticTransfer.SectionStatements
import Functoriality.SmallRank.Statements.SymplecticTransfer.GeneralLinearStatements
import Functoriality.SmallRank.Statements.SymplecticTransfer.FlatSectionStatements
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
namespace Fr
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

def Min (R : Rows F n) : Prop := (∀ i, IsInt (R i)) ∧ (∀ i, R i ≠ 0) ∧
  ∀ y, IsInt (y ᵥ* R) → ∀ k, y k ≠ 0 → ‖ev (R k)‖ ≤ 2 * ‖ev (y ᵥ* R)‖
theorem Min.one_le {R : Rows F n} (h : Min R) (i : Fin n) : 1 ≤ ‖ev (R i)‖ :=
  (h.1 i).one_le (h.2.1 i)

theorem exists_min (R : Rows F n) (hR : ∀ y, y ᵥ* R = 0 → y = 0) :
    ∃ a : GL (Fin n) F, Min (a.val * R) := by
  classical
  let A : Set (Matrix (Fin n) (Fin n) F) := {a | a.det ≠ 0 ∧ ∀ i, IsInt ((a * R) i)}
  let P : Matrix (Fin n) (Fin n) F → ℝ := fun a => ∏ i, ‖ev ((a * R) i)‖
  have hne : ∀ a ∈ A, ∀ i, (a * R) i ≠ 0 := fun a ha i h => by
    have : a i = 0 := hR _ (by rw [← h]; rfl)
    exact ha.1 (det_eq_zero_of_row_eq_zero i fun j => congrFun this j)
  have h1 : ∀ a ∈ A, ∀ i, 1 ≤ ‖ev ((a * R) i)‖ := fun a ha i => (ha.2 i).one_le (hne a ha i)
  have hP : ∀ x ∈ P '' A, 1 ≤ x := by
    rintro _ ⟨a, ha, rfl⟩
    exact le_trans (by simp) (Finset.prod_le_prod₀ (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
      fun i _ => h1 a ha i)
  have hA : (P '' A).Nonempty := by
    choose m hm b hb using fun p : Fin n × (Fin n ⊕ Fin n) => CellEstimates.exists_den (R p.1 p.2)
    have h0 : ((∏ p, m p : ℕ) : F) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun p _ => by have := hm p; omega)
    refine ⟨_, ((∏ p, m p : ℕ) : F) • 1, ⟨by simp only [det_smul, det_one, mul_one]; exact pow_ne_zero _ h0,
      fun i j => ?_⟩, rfl⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ (i, j))
    refine ⟨c * b (i, j), ?_⟩
    rw [hc, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    have : algebraMap (𝓞 F) F (b (i, j)) = _ := hb (i, j)
    simp only [map_mul, map_natCast, Nat.cast_mul]
    rw [this]; ring
  have hs : 1 ≤ sInf (P '' A) := le_csInf hA hP
  obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hA (b := 2 * sInf (P '' A)) (by linarith)
  refine ⟨GeneralLinearGroup.mkOfDetNeZero a ha.1, ha.2, hne a ha, fun y hy k hk => ?_⟩
  change IsInt (y ᵥ* (a * R)) at hy
  change ‖ev ((a * R) k)‖ ≤ 2 * ‖ev (y ᵥ* (a * R))‖
  have e : a.updateRow k (y ᵥ* a) * R = (a * R).updateRow k (y ᵥ* (a * R)) := by
    rw [updateRow_mul, vecMul_vecMul]
  have hA' : a.updateRow k (y ᵥ* a) ∈ A := by
    refine ⟨?_, fun i => ?_⟩
    · rw [vecMul_eq_sum, det_updateRow_sum]
      exact smul_ne_zero hk ha.1
    · rw [e]
      by_cases h : i = k
      · subst h; rwa [updateRow_self]
      · rw [updateRow_ne h]; exact ha.2 i
  have hle : sInf (P '' A) ≤ P _ := csInf_le ⟨1, hP⟩ ⟨_, hA', rfl⟩
  have e1 : P a = ‖ev ((a * R) k)‖ * ∏ i ∈ Finset.univ.erase k, ‖ev ((a * R) i)‖ :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ k)).symm
  have e2 : P (a.updateRow k (y ᵥ* a)) =
      ‖ev (y ᵥ* (a * R))‖ * ∏ i ∈ Finset.univ.erase k, ‖ev ((a * R) i)‖ := by
    simp only [P, e]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), updateRow_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [updateRow_ne (Finset.ne_of_mem_erase hi)]
  have hpos : 0 < ∏ i ∈ Finset.univ.erase k, ‖ev ((a * R) i)‖ :=
    Finset.prod_pos fun i _ => lt_of_lt_of_le one_pos (h1 a ha i)
  refine le_of_mul_le_mul_right ?_ hpos
  rw [← e1, mul_assoc, ← e2]; linarith

def act (u : InfinitePlace F → Fin n → ℝ) (R : Rows F n) : InfinitePlace F → Fin n ⊕ Fin n → ℝ :=
  fun w => u w ᵥ* R.map (re w)
theorem act_ev (y : Fin n → F) (R : Rows F n) : act (ev y) R = ev (y ᵥ* R) := by
  ext w j; simp [act, ev, vecMul, dotProduct]
theorem act_sub (u u' : InfinitePlace F → Fin n → ℝ) (R : Rows F n) :
    act (u - u') R = act u R - act u' R := by
  ext w j; simp [act, sub_vecMul]
theorem act_smul (c : ℝ) (u : InfinitePlace F → Fin n → ℝ) (R : Rows F n) :
    act (c • u) R = c • act u R := by
  ext w j; simp [act, smul_vecMul]
theorem norm_act_le {u : InfinitePlace F → Fin n → ℝ} {R : Rows F n} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ w i, |u w i| * ‖ev (R i)‖ ≤ b) : ‖act u R‖ ≤ n * b := by
  refine pi_pi_norm_le_of_abs_le (by positivity) fun w j => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul Finset.univ _ b fun i _ => le_trans ?_ (h w i)).trans (by simp))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_apply_apply_le_pi_norm (ev (R i)) w j) (abs_nonneg _)

theorem eps_bd (n : ℕ) {l : ℝ} (hl : 0 ≤ l) : (n : ℝ) * ((4 * (n + 1 : ℝ))⁻¹ * l) ≤ l / 4 := by
  rw [← mul_assoc, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right ?_ hl
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith

theorem index_bd (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (n : ℕ) :
    ∃ e : ℕ, 1 ≤ e ∧ ∀ R : Rows F n, Min R → HasBoundedIndex e R := by
  classical
  obtain ⟨Q, hQ⟩ := dirichlet F (Fin n) (ε := (4 * (n + 1 : ℝ))⁻¹) (by positivity)
  refine ⟨Q.factorial, Q.factorial_pos, fun R hR => ⟨hR.1, fun y hy => ?_⟩⟩
  obtain ⟨q, hq1, hqQ, z, hz, h⟩ := hQ (ev y)
  have e : (q : ℝ) • ev y - ev z = ev ((q : F) • y - z) := by ext w j; simp [ev]
  rw [e] at h
  have hx : IsInt (((q : F) • y - z) ᵥ* R) := by
    rw [sub_vecMul, smul_vecMul]; exact (hy.nsmul1 q).sub1 (hz.vecMul1 hR.1)
  have h0 : (q : F) • y - z = 0 := by
    generalize (q : F) • y - z = x at h hx
    by_contra h0
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun i => x i ≠ 0)
      (fun i => ‖ev (R i)‖) (by
        obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
        exact ⟨j, by simpa using hj⟩)
    have h1 := hR.2.2 x hx k (by simpa using hk)
    have h2 := norm_act_le (u := ev x) (R := R) (b := (4 * (n + 1 : ℝ))⁻¹ * ‖ev (R k)‖)
      (by positivity) fun w i => by
        by_cases hi : x i = 0
        · simp only [ev, hi, map_zero, abs_zero, zero_mul]; positivity
        · exact mul_le_mul ((abs_apply_apply_le_pi_norm _ w i).trans h) (hmax i (by simpa using hi))
            (norm_nonneg _) (by positivity)
    rw [act_ev] at h2
    linarith [eps_bd n (norm_nonneg (ev (R k))), hR.one_le k]
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hq1 hqQ
  rw [hc, mul_comm, Nat.cast_mul, mul_smul, sub_eq_zero.1 h0]
  exact hz.nsmul1 c

theorem top_bd (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : Rows F n, Min R → ∀ k (u : InfinitePlace F → Fin n → ℝ),
      (∀ w i, u w i ≠ 0 → ‖ev (R i)‖ ≤ ‖ev (R k)‖) →
      ∀ w, |u w k| * ‖ev (R k)‖ ≤ K * ‖act u R‖ := by
  classical
  obtain ⟨Q, hQ⟩ := dirichlet F (Fin n) (ε := (4 * (n + 1 : ℝ))⁻¹) (by positivity)
  refine ⟨4 * Q, by positivity, fun R hR k u hu w => ?_⟩
  by_cases h0 : u w k = 0
  · rw [h0, abs_zero, zero_mul]; positivity
  have hp : 0 < |u w k| := abs_pos.2 h0
  obtain ⟨q, hq1, hqQ, z, hz, h⟩ := hQ (|u w k|⁻¹ • u)
  let z' : Fin n → F := fun i => if ‖ev (R i)‖ ≤ ‖ev (R k)‖ then z i else 0
  have hz' : IsInt z' := fun i => by
    simp only [z']; split_ifs
    exacts [hz i, ⟨0, by simp⟩]
  have hk : z' k ≠ 0 := fun hk => by
    have hk' : z k = 0 := by simpa [z'] using hk
    have := (abs_apply_apply_le_pi_norm _ w k).trans h
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ev, hk', map_zero, sub_zero, abs_mul,
      abs_inv, abs_abs, inv_mul_cancel₀ hp.ne', mul_one, Nat.abs_cast] at this
    have h3 : (4 * (n + 1 : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h4 : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    linarith
  have h1 := hR.2.2 z' (hz'.vecMul1 hR.1) k hk
  have h2 := norm_act_le (u := (q : ℝ) • |u w k|⁻¹ • u - ev z') (R := R)
    (b := (4 * (n + 1 : ℝ))⁻¹ * ‖ev (R k)‖) (by positivity) fun w' i => by
      by_cases hi : ‖ev (R i)‖ ≤ ‖ev (R k)‖
      · refine mul_le_mul (le_trans (le_of_eq ?_) ((abs_apply_apply_le_pi_norm _ w' i).trans h)) hi
          (norm_nonneg _) (by positivity)
        simp [ev, z', if_pos hi]
      · have : u w' i = 0 := by by_contra h; exact hi (hu _ _ h)
        have e : ((q : ℝ) • |u w k|⁻¹ • u - ev z') w' i = 0 := by
          simp [ev, z', if_neg hi, this]
        rw [e, abs_zero, zero_mul]; positivity
  rw [act_sub, act_smul, act_smul, act_ev] at h2
  have h3 := norm_sub_norm_le (ev (z' ᵥ* R)) ((q : ℝ) • |u w k|⁻¹ • act u R)
  rw [norm_sub_rev, norm_smul, norm_smul, Real.norm_natCast, Real.norm_eq_abs, abs_inv, abs_abs] at h3
  have h4 : (q : ℝ) * (|u w k|⁻¹ * ‖act u R‖) ≤ Q * (|u w k|⁻¹ * ‖act u R‖) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hqQ) (by positivity)
  have h5 : ‖ev (R k)‖ ≤ 4 * Q * (|u w k|⁻¹ * ‖act u R‖) := by
    linarith [eps_bd n (norm_nonneg (ev (R k)))]
  refine (mul_le_mul_of_nonneg_left h5 hp.le).trans (le_of_eq ?_)
  field_simp
end Fr
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
namespace Fr
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

theorem all_bd (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : Rows F n, Min R → ∀ (u : InfinitePlace F → Fin n → ℝ) w i,
      |u w i| * ‖ev (R i)‖ ≤ C * ‖act u R‖ := by
  classical
  obtain ⟨K, hK, h⟩ := top_bd F n
  refine ⟨K * (1 + n * K) ^ n, by positivity, fun R hR => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + n * K := le_add_of_nonneg_right (by positivity)
  have key : ∀ T : Finset (Fin n), ∀ u : InfinitePlace F → Fin n → ℝ,
      (∀ w i, u w i ≠ 0 → i ∈ T) →
      ∀ w i, |u w i| * ‖ev (R i)‖ ≤ K * (1 + n * K) ^ T.card * ‖act u R‖ := by
    intro T
    induction T using Finset.induction_on_max_value (fun i => ‖ev (R i)‖) with
    | empty =>
      intro u hu w i
      have : u w i = 0 := by by_contra h; simpa using hu w i h
      rw [this, abs_zero, zero_mul]; positivity
    | insert k T hk hmax ih =>
      intro u hu w i
      have hb : ∀ w, |u w k| * ‖ev (R k)‖ ≤ K * ‖act u R‖ := h R hR k u fun w i hi => by
        rcases Finset.mem_insert.1 (hu w i hi) with rfl | h
        exacts [le_rfl, hmax i h]
      rw [Finset.card_insert_of_notMem hk]
      by_cases hi : i = k
      · subst hi
        refine (hb w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact le_mul_of_one_le_right hK (one_le_pow₀ h1)
      let uk : InfinitePlace F → Fin n → ℝ := fun w j => if j = k then u w j else 0
      have h2 : ‖act uk R‖ ≤ n * (K * ‖act u R‖) := norm_act_le (by positivity) fun w j => by
        by_cases hj : j = k
        · subst hj; simpa [uk] using hb w
        · simp only [uk, if_neg hj, abs_zero, zero_mul]; positivity
      have h3 := ih (u - uk) (fun w j hj => by
        by_cases hj' : j = k
        · simp [uk, hj'] at hj
        · exact (Finset.mem_insert.1 (hu w j (by simpa [uk, hj'] using hj))).resolve_left hj') w i
      have e : (u - uk) w i = u w i := by simp [uk, hi]
      rw [e, act_sub] at h3
      refine h3.trans ?_
      rw [pow_succ, ← mul_assoc, mul_assoc _ (1 + n * K)]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
      linarith
  intro u w i
  simpa using key Finset.univ u (fun _ _ _ => Finset.mem_univ _) w i

theorem loc_bd {C : ℝ} {R : Rows F n} (h : ∀ (u : InfinitePlace F → Fin n → ℝ) w i,
      |u w i| * ‖ev (R i)‖ ≤ C * ‖act u R‖) (w : InfinitePlace F) (u : Fin n → ℝ) (i : Fin n) :
    |u i| * ‖ev (R i)‖ ≤ C * ‖u ᵥ* R.map (re w)‖ := by
  classical
  have := h (Pi.single w u) w i
  have e : act (Pi.single w u) R = Pi.single w (u ᵥ* R.map (re w)) := by
    funext w'
    by_cases hw : w' = w
    · subst hw; simp [act]
    · simp [act, Pi.single_eq_of_ne hw]
  rwa [e, Pi.norm_single, Pi.single_eq_same] at this

theorem prod_le_minor {κ : Type} [Fintype κ] (A : Matrix (Fin n) κ ℝ) (l : Fin n → ℝ)
    (hl : ∀ i, 1 ≤ l i) {C : ℝ} (hC : 0 ≤ C) (h : ∀ (u : Fin n → ℝ) i, |u i| * l i ≤ C * ‖u ᵥ* A‖) :
    ∏ i, l i ≤ n.factorial * C ^ n * ⨆ σ : Fin n → κ, |(A.submatrix id σ).det| := by
  classical
  obtain ⟨σ0, h0⟩ := exists_minor_ne A fun y hy => funext fun i => by
    have := h y i
    rw [hy, norm_zero, mul_zero] at this
    have h2 := abs_nonneg (y i)
    exact abs_eq_zero.1 (le_antisymm (by nlinarith [hl i]) h2)
  have : Nonempty (Fin n → κ) := ⟨σ0⟩
  obtain ⟨σ, hσ⟩ := Finite.exists_max fun σ : Fin n → κ => |(A.submatrix id σ).det|
  have hp : 0 < |(A.submatrix id σ).det| := (abs_pos.2 h0).trans_le (hσ σ0)
  have hne := abs_pos.1 hp
  have hB : ∀ i j, |((A.submatrix id σ)⁻¹ * A) i j| ≤ 1 := fun i j => by
    have := hσ (Function.update σ i j)
    rw [← cramer_minor A σ hne, abs_mul] at this
    exact (mul_le_iff_le_one_right hp).1 this
  have hD : ∀ i j, |((A.submatrix id σ)⁻¹ * diagonal l) i j| ≤ C := fun i j => by
    rw [mul_diagonal, abs_mul, abs_of_nonneg (by linarith [hl j] : 0 ≤ l j)]
    refine (h _ j).trans (mul_le_of_le_one_right hC ?_)
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun t => hB i t
  have h2 := Matrix.det_le (abv := AbsoluteValue.abs) (A := (A.submatrix id σ)⁻¹ * diagonal l)
    (x := C) hD
  simp only [det_mul, det_diagonal, det_nonsing_inv, Ring.inverse_eq_inv', AbsoluteValue.abs_apply,
    abs_mul, abs_inv, Fintype.card_fin, nsmul_eq_mul] at h2
  rw [inv_mul_le_iff₀ hp] at h2
  refine (le_abs_self _).trans (h2.trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (le_ciSup (f := fun σ : Fin n → κ => |(A.submatrix id σ).det|) (Finite.bddAbove_range _) σ)
    (by positivity)

theorem one_le_prod_of {ι : Type} (s : Finset ι) {f : ι → ℝ} (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  le_trans (by simp) (Finset.prod_le_prod₀ (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
    fun i _ => h i)
theorem le_prod_of {ι : Type} [Fintype ι] {f : ι → ℝ} (h : ∀ i, 1 ≤ f i) (i : ι) :
    f i ≤ ∏ j, f j := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact le_mul_of_one_le_right (by linarith [h i]) (one_le_prod_of _ h)

theorem red_of_min (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : Rows F n, Min R → Red C R := by
  obtain ⟨C, hC, h⟩ := all_bd F n
  let D : ℝ := n.factorial * C ^ n
  refine ⟨max (D ^ Fintype.card (InfinitePlace F)) C, le_max_of_le_right hC, fun R hR => ?_⟩
  have hl := loc_bd (h R hR)
  let p : InfinitePlace F → ℝ := fun w => D * ⨆ σ : Fin n → Fin n ⊕ Fin n, w (R.submatrix id σ).det
  have h1 : ∀ w, ∏ i, ‖ev (R i)‖ ≤ p w := fun w => by
    refine (prod_le_minor _ _ hR.one_le hC (hl w)).trans (le_of_eq ?_)
    refine congrArg _ (iSup_congr fun σ => ?_)
    rw [← abs_re, RingHom.map_det]; rfl
  have h2 : ∀ w, 1 ≤ p w := fun w => (one_le_prod_of _ hR.one_le).trans (h1 w)
  have h3 : ∏ w, p w ≤ max (D ^ Fintype.card (InfinitePlace F)) C * RowsHeight R := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (rowHeight_HR_nonneg R)
  refine ⟨(one_le_prod_of _ h2).trans h3, fun w => ⟨fun i j => ?_, fun u => ?_⟩⟩
  · rw [← abs_re]
    exact (abs_apply_apply_le_pi_norm (ev (R i)) w j).trans ((le_prod_of hR.one_le i).trans
      ((h1 w).trans ((le_prod_of h2 w).trans h3)))
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => le_trans ?_ (hl w u i)
    exact le_mul_of_one_le_right (abs_nonneg _) (hR.one_le i)

theorem core : StCore F n := by
  obtain ⟨e, he, h1⟩ := index_bd F n
  obtain ⟨C, hC, h2⟩ := red_of_min F n
  refine ⟨e, C, he, hC, fun R hR => ?_⟩
  obtain ⟨a, ha⟩ := exists_min R hR
  exact ⟨a, h1 _ ha, h2 _ ha⟩
end Fr
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
namespace Fr
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

theorem J_mInt (v : Pl F) : IsIntegralMatrixAt v (J (Fin n) F) := by
  rintro (i | i) (j | j) <;> simp only [J, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, CellEstimates.finitePlaceAbs₂_neg,
    CellEstimates.finitePlaceAbs₂_zero, zero_le_one] <;> exact IsIntegralMatrixAt.one i j

theorem rows_inj {g : Mat n F} (hg : g ∈ Sp n F) (y : Fin n → F) (h : y ᵥ* g.toRows₂ = 0) :
    y = 0 := by
  have hu := SymplecticGroup.symplectic_det hg
  have : y ᵥ* (g * g⁻¹).toRows₂ = 0 := by rw [toRows₂_mul', ← vecMul_vecMul, h, zero_vecMul]
  rw [mul_nonsing_inv _ hu] at this
  ext j
  simpa [vecMul, dotProduct, toRows₂, one_apply] using congrFun this (Sum.inr j)

theorem rows_isotropic {g : Mat n F} (hg : g ∈ Sp n F) :
    g.toRows₂ * J (Fin n) F * g.toRows₂ᵀ = 0 := by
  have := SymplecticGroup.mem_iff.1 hg
  ext i j
  exact congrFun (congrFun this (Sum.inr i)) (Sum.inr j)

theorem exists_completion {v : Pl F} {R : Rows F n} (hR : R * J (Fin n) F * Rᵀ = 0)
    (hinj : ∀ y, y ᵥ* R = 0 → y = 0) (hP : Prim v R) :
    ∃ k ∈ Sp n F, IsIntegralMatrixAt v k ∧ k.toRows₂ = R := by
  obtain ⟨σ, hσ, hI⟩ := exists_max_minor v R hinj
  have h1 : IsIntegralMatrixAt v (R.submatrix id σ)⁻¹ := fun i => (hP ((R.submatrix id σ)⁻¹ i)).1 (hI i)
  obtain ⟨S, hS, hRS⟩ : ∃ S : Matrix (Fin n ⊕ Fin n) (Fin n) F, IsIntegralMatrixAt v S ∧ R * S = 1 := by
    refine ⟨(1 : Mat n F).submatrix id σ * (R.submatrix id σ)⁻¹,
      IsIntegralMatrixAt.mul (fun i j => IsIntegralMatrixAt.one i (σ j)) h1, ?_⟩
    have : R * (1 : Mat n F).submatrix id σ = R.submatrix id σ := by
      ext i j; simp [mul_apply, one_apply]
    rw [← Matrix.mul_assoc, this, mul_nonsing_inv _ (Ne.isUnit hσ)]
  have hJ : ∀ {m : Type} (X : Matrix (Fin n ⊕ Fin n) m F), J (Fin n) F * (J (Fin n) F * X) = -X := by
    intro m X; rw [← Matrix.mul_assoc, J_squared]; simp
  have hSR : Sᵀ * Rᵀ = 1 := by rw [← transpose_mul, hRS, transpose_one]
  set B := Sᵀ * (J (Fin n) F * S) with hB
  have hBI : IsIntegralMatrixAt v B := hS.transpose.mul ((J_mInt v).mul hS)
  have hBT : Bᵀ = -B := by
    simp [hB, transpose_mul, J_transpose, Matrix.mul_assoc]
  let β : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => if i < j then -B i j else 0
  have hβI : IsIntegralMatrixAt v β := fun i j => by
    simp only [β, of_apply]; split_ifs
    · rw [CellEstimates.finitePlaceAbs₂_neg]; exact hBI i j
    · rw [CellEstimates.finitePlaceAbs₂_zero]; exact zero_le_one
  have hβ : B + β - βᵀ = 0 := by
    ext i j
    have e : B j i = -B i j := congrFun (congrFun hBT i) j
    simp only [β, Matrix.sub_apply, Matrix.add_apply, transpose_apply, of_apply, Matrix.zero_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp only [lt_irrefl, if_false]; linear_combination e / 2
    · simp [h, h.not_gt, e]
  have hR' : R * (J (Fin n) F * Rᵀ) = 0 := by rw [← Matrix.mul_assoc, hR]
  have hA : IsIntegralMatrixAt v (Sᵀ * J (Fin n) F + β * R) := (hS.transpose.mul (J_mInt v)).add (hβI.mul hP.mInt)
  have e12 : (Sᵀ * J (Fin n) F + β * R) * J (Fin n) F * Rᵀ = -1 := by
    simp [Matrix.add_mul, Matrix.mul_assoc, hJ, hR', hSR]
  have e21 : R * J (Fin n) F * (Sᵀ * J (Fin n) F + β * R)ᵀ = 1 := by
    have := congrArg transpose e12
    simp only [transpose_mul, transpose_transpose, J_transpose, transpose_neg, transpose_one,
      Matrix.neg_mul, Matrix.mul_neg, neg_inj] at this
    rw [Matrix.mul_assoc, this]
  have e11 : (Sᵀ * J (Fin n) F + β * R) * J (Fin n) F * (Sᵀ * J (Fin n) F + β * R)ᵀ = 0 := by
    rw [← hβ]
    have a1 : Sᵀ * J (Fin n) F * J (Fin n) F * (Sᵀ * J (Fin n) F + β * R)ᵀ = B - βᵀ := by
      simp only [transpose_add, transpose_mul, transpose_transpose, J_transpose, Matrix.mul_assoc,
        hJ, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_add, neg_neg]
      rw [← Matrix.mul_assoc Sᵀ Rᵀ, hSR, Matrix.one_mul, sub_eq_add_neg]
    have a2 : β * R * J (Fin n) F * (Sᵀ * J (Fin n) F + β * R)ᵀ = β := by
      rw [Matrix.mul_assoc β, Matrix.mul_assoc β, e21, Matrix.mul_one]
    rw [Matrix.add_mul, Matrix.add_mul, a1, a2]; abel
  refine ⟨fromRows (Sᵀ * J (Fin n) F + β * R) R, ?_, ?_, toRows₂_fromRows _ _⟩
  · rw [SymplecticGroup.mem_iff, transpose_fromRows, fromRows_mul, fromRows_mul_fromCols,
      e11, e12, e21, hR]
    rfl
  · rintro (i | i) j
    · exact hA i j
    · exact hP.mInt i j

theorem inLocalMaxCompactSp_of {v : Pl F} {k : Mat n F} (hk : k ∈ Sp n F) (hI : IsIntegralMatrixAt v k) :
    InLocalMaxCompactSp (k.map (toV v)) := by
  refine ⟨SymplecticGroup.map_mem hk (toV v), fun i j => ?_⟩
  rw [map_apply, norm_toCompletion_eq_finitePlaceAbs]; exact hI i j

theorem frame : StFrame F n := by
  intro g hg c v hP
  have hc : c.valᵀ.det ≠ 0 := by
    rw [det_transpose]; exact ((isUnit_iff_isUnit_det _).1 c.isUnit).ne_zero
  have h1 : c.valᵀ * g.toRows₂ * J (Fin n) F * (c.valᵀ * g.toRows₂)ᵀ = 0 := by
    have : c.valᵀ * g.toRows₂ * J (Fin n) F * (c.valᵀ * g.toRows₂)ᵀ =
        c.valᵀ * (g.toRows₂ * J (Fin n) F * g.toRows₂ᵀ) * c.valᵀᵀ := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [this, rows_isotropic hg, Matrix.mul_zero, Matrix.zero_mul]
  have h2 : ∀ y, y ᵥ* (c.valᵀ * g.toRows₂) = 0 → y = 0 := fun y hy => by
    rw [← vecMul_vecMul] at hy
    by_contra h
    exact hc (exists_vecMul_eq_zero_iff.1 ⟨y, h, rows_inj hg _ hy⟩)
  obtain ⟨k, hk, hI, e⟩ := exists_completion h1 h2 hP
  have h3 : g.toRows₂ = (siegelLeviBlockMatrix c * k).toRows₂ := by
    rw [lowerRows_siegelLeviMatrix_mul, e, ← Matrix.mul_assoc, ← transpose_mul, Units.mul_inv, transpose_one,
      Matrix.one_mul]
  obtain ⟨b, hb, e'⟩ := exists_eq_siegelUnipotent_mul_of_lowerRows_eq hg (mul_mem (mM_mem_symplectic c) hk) h3
  exact ⟨b, k, hb, inLocalMaxCompactSp_of hk hI, by rw [Matrix.mul_assoc]; exact e'⟩
end Fr
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
namespace Fr
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {n : ℕ}

def Rel (γ γ' : Mat n F) : Prop := ∃ a : GL (Fin n) F, γ.toRows₂ = a.val * γ'.toRows₂
theorem Rel.refl (γ : Mat n F) : Rel γ γ := ⟨1, by simp⟩
theorem Rel.symm {γ γ' : Mat n F} (h : Rel γ γ') : Rel γ' γ := by
  obtain ⟨a, h⟩ := h
  exact ⟨a⁻¹, by rw [h, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]⟩
theorem Rel.trans {γ γ' γ'' : Mat n F} (h : Rel γ γ') (h' : Rel γ' γ'') : Rel γ γ'' := by
  obtain ⟨a, h⟩ := h
  obtain ⟨a', h'⟩ := h'
  exact ⟨a * a', by rw [h, h', Units.val_mul, Matrix.mul_assoc]⟩
def IsFrame (c : Pl F → GL (Fin n) F) (g : Mat n F) : Prop :=
  ∀ v, ∃ (b : Matrix (Fin n) (Fin n) F) (k : Mat n F), b.IsSymm ∧ InLocalMaxCompactSp (k.map (toV v)) ∧
    g = siegelUnipotentMatrix b * siegelLeviBlockMatrix (c v) * k
end Fr
end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {𝓕 : Frames F S0 n} {b0 b1 ς κ : ℝ}

theorem Weil.gauss {ψ : Psi F S0} {C : Cover F n} {γ0 : ℂ} (ω : Weil ψ C γ0)
    {β : Matrix (Fin n) (Fin n) F} (hβ : β.IsSymm) (r' : Fin n → F) {N : 𝓞 F} (hN : PrimeTo S0 N)
    (y : Fin n → F) : ω.ev (ω.act (C.wt * C.nt β) (ω.ind r' N)) y = γ0 * gaussFourierIntegral ψ β r' N y := by
  have hN0 : (N : F) ≠ 0 := by exact_mod_cast hN.1
  rw [ω.act_mul, ω.ev_w _ r' N y hN fun x hx => ?_, gaussFourierIntegral]
  · congr 3
    funext z
    rw [ω.ev_n _ _ _ hβ, ω.ev_ind _ _ _ hN, if_pos fun i => ?_, mul_one, ← ψ.f_add]
    · rfl
    · simp [hN0]
  · rw [ω.ev_n _ _ _ hβ, ω.ev_ind _ _ _ hN] at hx
    by_contra h
    exact hx (by rw [if_neg h, mul_zero])

end AdelicSymplecticBasics
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
def TransferHypotheses₂ {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
    (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n) (M : Mps ψ n) : Prop :=
  InputsAB ψ m ∧ InputsExt F S0 n ∧ InputsLoc ψ m σ0 ℒ M ∧ LBasic ψ m σ0 ℒ
end SymplecticTransfer
end
end
