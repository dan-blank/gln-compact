import Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.MatrixIntegrality
import Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Functoriality.SmallRank.LFunctions.UnitaryConverse.FiniteSupportCount
import Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Places
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SiegelUnipotentShape

section blk
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
theorem unip_shape (h : UnitaryLift.EvenUnitaryGroup n A) (h21 : (UnitaryLift.mat h).toBlocks₂₁ = 0) (h11 : (UnitaryLift.mat h).toBlocks₁₁ = 1) :
    (UnitaryLift.mat h).toBlocks₂₂ = 1 ∧ (UnitaryLift.mat h).toBlocks₁₂ + ((UnitaryLift.mat h).toBlocks₁₂)ᴴ = 0 := by
  have e : UnitaryLift.mat h * UnitaryLift.EvenFormMatrix n A * (UnitaryLift.mat h)ᴴ = UnitaryLift.EvenFormMatrix n A := h.2
  have hm : UnitaryLift.mat h = fromBlocks 1 (UnitaryLift.mat h).toBlocks₁₂ 0 (UnitaryLift.mat h).toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks (UnitaryLift.mat h)]
    rw [h11, h21]
  generalize (UnitaryLift.mat h).toBlocks₁₂ = b at hm ⊢
  generalize (UnitaryLift.mat h).toBlocks₂₂ = d at hm ⊢
  have e' : fromBlocks 1 b 0 d * fromBlocks (0 : Matrix (Fin n) (Fin n) A) 1 1 0 * (fromBlocks 1 b 0 d)ᴴ =
      fromBlocks 0 1 1 0 := by rw [← hm]; exact e
  clear e hm
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply] at e'
  have e := e'
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    conjTranspose_one, conjTranspose_zero] at e
  obtain ⟨e1, e2, e3, e4⟩ := Matrix.fromBlocks_inj.1 e
  exact ⟨e3, e1⟩
theorem nil_sq (h : UnitaryLift.EvenUnitaryGroup n A) (h21 : (UnitaryLift.mat h).toBlocks₂₁ = 0) (h11 : (UnitaryLift.mat h).toBlocks₁₁ = 1) :
    (UnitaryLift.mat h - 1) * (UnitaryLift.mat h - 1) = 0 := by
  obtain ⟨h22, -⟩ := unip_shape h h21 h11
  have hm : UnitaryLift.mat h - 1 = fromBlocks 0 (UnitaryLift.mat h).toBlocks₁₂ 0 0 := by
    conv_lhs => rw [← fromBlocks_toBlocks (UnitaryLift.mat h)]
    rw [h11, h21, h22]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [hm, fromBlocks_multiply]; simp
end blk
section pw
variable {A : Type} [Ring A] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem pow_unip (u : Matrix ι ι A) (hu : u * u = 0) (e : ℕ) : (1 + u) ^ e = 1 + (e : A) • u := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, hu, smul_zero, add_zero]
    rw [Nat.cast_succ, add_smul, one_smul]; abel
end pw

section intg
variable {F : Type} [Field F] [NumberField F]
theorem int_in {p : ℕ} (hpp : p.Prime) (w : Pl F) (hp : (p : 𝓞 F) ∉ w.asIdeal) :
    ∃ b : ℕ, b.Coprime p ∧ (b : 𝓞 F) ∈ w.asIdeal := by
  have ha0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have ham : ((Ideal.absNorm w.asIdeal : ℕ) : 𝓞 F) ∈ w.asIdeal := Ideal.absNorm_mem _
  obtain ⟨k, b, hb, hab⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha0 p hpp.ne_one
  refine ⟨b, ((Nat.Prime.coprime_iff_not_dvd hpp).2 hb).symm, ?_⟩
  rw [hab, Nat.cast_mul, Nat.cast_pow] at ham
  rcases w.isPrime.mem_or_mem ham with h | h
  · exact absurd (w.isPrime.mem_of_pow_mem _ h) hp
  · exact h
theorem nat_norm_le (w : Pl F) (c : ℕ) : ‖(c : Fv F w)‖ ≤ 1 := by
  have := SymplecticTransfer.norm_toCompletion_integer_le_one (v := w) (c : 𝓞 F)
  simpa using this
theorem nat_norm_half (w : Pl F) (c : ℕ) (h : (c : 𝓞 F) ∈ w.asIdeal) : ‖(c : Fv F w)‖ ≤ 1 / 2 := by
  have h1 := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := w) (c : 𝓞 F)).2 h
  have h2 := (SymplecticTransfer.norm_lt_one_iff _).1 h1
  have h3 : (SymplecticTransfer.qv w)⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (SymplecticTransfer.two_le_residueCard₃ w)
  simpa using h2.trans h3
theorem small_mul (p : ℕ) (hpp : p.Prime) {ι : Type} [Fintype ι] (u : ι → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :
    ∃ e : ℕ, e.Coprime p ∧ ∀ w : Pl F, (p : 𝓞 F) ∉ w.asIdeal → ∀ i, ‖AutomorphicRepresentationsGL.ev w ((e : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * u i)‖ ≤ 1 := by
  have hev : ∀ᶠ w in Filter.cofinite, ∀ i, ‖AutomorphicRepresentationsGL.ev w (u i)‖ ≤ 1 :=
    Filter.eventually_all.2 fun i => AutomorphicRepresentationsGL.ev_int (u i)
  have hT : {w : Pl F | ¬ ∀ i, ‖AutomorphicRepresentationsGL.ev w (u i)‖ ≤ 1}.Finite := hev
  choose! b hbc hbm using fun (w : Pl F) (hw : (p : 𝓞 F) ∉ w.asIdeal) => int_in hpp w hw
  let T := hT.toFinset.filter (fun w => (p : 𝓞 F) ∉ w.asIdeal)
  let c := ∏ w ∈ T, b w
  let M : ℝ := ∑ w ∈ hT.toFinset, ∑ i, ‖AutomorphicRepresentationsGL.ev w (u i)‖
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  refine ⟨c ^ n, Nat.Coprime.pow_left n (Nat.Coprime.prod_left fun w hw => hbc w (Finset.mem_filter.1 hw).2),
    fun w hw i => ?_⟩
  rw [map_mul, map_natCast, norm_mul]
  by_cases hg : ∀ j, ‖AutomorphicRepresentationsGL.ev w (u j)‖ ≤ 1
  · exact mul_le_one₀ (nat_norm_le w _) (norm_nonneg _) (hg i)
  have hwT : w ∈ hT.toFinset := hT.mem_toFinset.2 hg
  have hcw : (c : 𝓞 F) ∈ w.asIdeal := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem b (show w ∈ T from Finset.mem_filter.2 ⟨hwT, hw⟩)
    rw [show c = b w * k from hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (hbm w hw)
  have hc := nat_norm_half w c hcw
  have hM : ‖AutomorphicRepresentationsGL.ev w (u i)‖ ≤ M :=
    (Finset.single_le_sum (f := fun j => ‖AutomorphicRepresentationsGL.ev w (u j)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun v => ∑ j, ‖AutomorphicRepresentationsGL.ev v (u j)‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hwT)
  rw [Nat.cast_pow, norm_pow]
  calc ‖(c : Fv F w)‖ ^ n * ‖AutomorphicRepresentationsGL.ev w (u i)‖ ≤ (1 / 2) ^ n * 2 ^ n :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hc n) (hM.trans hn.le) (norm_nonneg _) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num
end intg
end SiegelUnipotentShape
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL dbl)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SiegelUnipotentPower
open SiegelUnipotentShape
section loc
variable [Rank] {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem component_mem_integralGL_of_norm_le_one (w : Pl F) (z : UUa F) (h1 : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (UnitaryLift.mat z i j)‖ ≤ 1)
    (h2 : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (UnitaryLift.mat z⁻¹ i j)‖ ≤ 1) : unitaryLocalComponent w z ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  apply Subgroup.subset_closure
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · exact h1 _ _
  · rw [← map_inv]; exact h2 _ _
theorem ent_le (w : Pl F) (e : ℕ) (v : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (hv : ∀ i j, ‖AutomorphicRepresentationsGL.ev w ((e : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * v i j)‖ ≤ 1) (i j) :
    ‖AutomorphicRepresentationsGL.ev w ((1 + (e : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • v) i j)‖ ≤ 1 := by
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add]
  refine SymplecticTransfer.norm_add_le_of_le_local ?_ (hv i j)
  rw [Matrix.one_apply]; split_ifs <;> simp
end loc

section main
variable [Rank] {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem mat_mul (a b : UUa F) : UnitaryLift.mat (a * b) = UnitaryLift.mat a * UnitaryLift.mat b := rfl
theorem mat_one : UnitaryLift.mat (1 : UUa F) = 1 := rfl
theorem mat_pow (a : UUa F) (e : ℕ) : UnitaryLift.mat (a ^ e) = UnitaryLift.mat a ^ e := by
  induction e with
  | zero => rfl
  | succ k ih => rw [pow_succ, mat_mul, ih, pow_succ]
theorem pow_mats (y : UUa F) (u : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (hy : UnitaryLift.mat y = 1 + u)
    (hu : u * u = 0) (e : ℕ) :
    UnitaryLift.mat (y ^ e) = 1 + (e : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • u ∧ UnitaryLift.mat (y ^ e)⁻¹ = 1 + (e : AutomorphicRepresentationsGL.FiniteAdeles₄ F) • (-u) := by
  have hinv : UnitaryLift.mat y⁻¹ = 1 + -u := by
    have h1 : (1 + u) * UnitaryLift.mat y⁻¹ = 1 := by rw [← hy, ← mat_mul, mul_inv_cancel]; rfl
    calc UnitaryLift.mat y⁻¹ = (1 + -u) * ((1 + u) * UnitaryLift.mat y⁻¹) := by
          rw [← Matrix.mul_assoc, add_mul, mul_add, mul_add]; simp [hu]
      _ = 1 + -u := by rw [h1, Matrix.mul_one]
  refine ⟨by rw [mat_pow, hy, pow_unip u hu], ?_⟩
  rw [← inv_pow, mat_pow, hinv, pow_unip (-u) (by rw [neg_mul_neg, hu])]
end main
end SiegelUnipotentPower
end WeightedShifting
end
end
section
open NumberField Matrix Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ConjugateApproximation
variable {F : Type} [Field F] [NumberField F]
theorem norm_le_iff_of_valuation_eq {w u : Pl F} (a : Fv F w) (b : Fv F u) (h : Valued.v a = Valued.v b) (M : ℕ) :
    ‖a‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ M ↔ ‖b‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ M := by
  by_cases ha : a = 0
  · have hb : b = 0 := by
      rw [ha, map_zero] at h; exact (Valuation.zero_iff _).1 h.symm
    simp only [ha, hb, norm_zero]
    constructor <;> intro _ <;> exact pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ _).le) _
  have hva : Valued.v a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  set k := WithZero.log (Valued.v a)
  have e1 : Valued.v a = WithZero.exp k := (WithZero.exp_log hva).symm
  have e2 : Valued.v b = WithZero.exp k := h ▸ e1
  rw [SymplecticTransfer.norm_of_val w e1, SymplecticTransfer.norm_of_val u e2, ← zpow_natCast, ← zpow_natCast, _root_.inv_zpow', _root_.inv_zpow',
    zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ w), zpow_le_zpow_iff_right₀ (SymplecticTransfer.one_lt_residueCard₇ u)]

section cm
variable [IsCMField F]
theorem v_star (x : AutomorphicRepresentationsGL.FiniteAdeles₄ F) (w : Pl F) : Valued.v (AutomorphicRepresentationsGL.ev w (star x)) = Valued.v (AutomorphicRepresentationsGL.ev (cP w) x) := by
  have h := (UnitaryLift.cA F).val x (cP w)
  have e := AutomorphyLiftingStatement.cPl_cPl w
  change Valued.v ((UnitaryLift.cA F).c x w) = _
  revert h
  generalize AutomorphyLiftingStatement.conjPlace F (AutomorphyLiftingStatement.conjPlace F w) = w' at e ⊢
  subst e
  intro h; exact h
theorem star_le (x : AutomorphicRepresentationsGL.FiniteAdeles₄ F) (w : Pl F) (M : ℕ) (h : ‖AutomorphicRepresentationsGL.ev (cP w) x‖ ≤ (SymplecticTransfer.qv (cP w))⁻¹ ^ M) :
    ‖AutomorphicRepresentationsGL.ev w (star x)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ M :=
  (norm_le_iff_of_valuation_eq _ _ (v_star x w) M).2 h
theorem conjPlace_conjPlace₅ (w : Pl F) : cP (cP w) = w := AutomorphyLiftingStatement.cPl_cPl w
end cm

section apx
variable [IsCMField F]
theorem approx {n : ℕ} (Xb : Matrix (Fin n) (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (hX : Xb + Xbᴴ = 0) (S T : Finset (Pl F))
    (hS : ∀ w ∈ S, cP w ∈ S) (M : ℕ) :
    ∃ B : Matrix (Fin n) (Fin n) F, B + Bᴴ = 0 ∧
      (∀ w ∈ S, ∀ i j, ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (B i j))‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ M) ∧
      (∀ w ∉ S, ∀ i j, ‖AutomorphicRepresentationsGL.ev w (Xb i j - algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (B i j))‖ ≤
        if w ∈ T then (SymplecticTransfer.qv w)⁻¹ ^ M else 1) := by
  have hSc : ∀ w, cP w ∈ S ↔ w ∈ S := fun w => ⟨fun h => conjPlace_conjPlace₅ w ▸ hS _ h, hS w⟩
  set T' := S ∪ T ∪ T.image cP with hT'
  have hTc : ∀ w, cP w ∈ T' → w ∈ T' := by
    intro w h
    simp only [hT', Finset.mem_union, Finset.mem_image] at h ⊢
    rcases h with (h | h) | ⟨t, ht, e⟩
    · exact Or.inl (Or.inl ((hSc w).1 h))
    · exact Or.inr ⟨cP w, h, conjPlace_conjPlace₅ w⟩
    · have : t = w := by rw [← conjPlace_conjPlace₅ t, e, conjPlace_conjPlace₅]
      exact Or.inl (Or.inr (this ▸ ht))
  have hTc' : ∀ w, cP w ∈ T' ↔ w ∈ T' := fun w => ⟨hTc w, fun h => hTc (cP w) (by rwa [conjPlace_conjPlace₅])⟩
  let Mw : Pl F → ℕ := fun w => if w ∈ T' then M else 0
  have hMw : ∀ w, Mw (cP w) = Mw w := fun w => by simp only [Mw, hTc']
  let f := algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)
  let h2 : AutomorphicRepresentationsGL.FiniteAdeles₄ F := f (2⁻¹ : F)
  have h22 : h2 + h2 = 1 := by
    simp only [h2]; rw [← map_add, ← two_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have hs2 : star h2 = h2 := by
    simp only [h2, f]; rw [← ArithmeticGroupCohomology.alg_star]; congr 1; simp
  let t : Fin n → Fin n → (v : Pl F) → Fv F v := fun i j w => if w ∈ S then 0 else AutomorphicRepresentationsGL.ev w (h2 * Xb i j)
  have ht : ∀ i j, ∀ᶠ w in cofinite, ‖t i j w‖ ≤ 1 := fun i j =>
    (AutomorphicRepresentationsGL.ev_int (h2 * Xb i j)).mono fun w hw => by
      simp only [t]; split_ifs
      · simp
      · exact hw
  have hq1 : ∀ w : Pl F, 0 ≤ (SymplecticTransfer.qv w)⁻¹ := fun w => inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le
  have hq2 : ∀ w : Pl F, (SymplecticTransfer.qv w)⁻¹ ≤ 1 := fun w => inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le
  let ε : ℝ := ∏ w ∈ T', (SymplecticTransfer.qv w)⁻¹ ^ M
  have hε : 0 < ε := Finset.prod_pos fun w _ => pow_pos (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ w)) M
  have hεw : ∀ w ∈ T', ε ≤ (SymplecticTransfer.qv w)⁻¹ ^ M := fun w hw => by
    simp only [ε]
    rw [← Finset.mul_prod_erase T' _ hw]
    exact mul_le_of_le_one_right (pow_nonneg (hq1 w) M)
      (Finset.prod_le_one₀ (fun v _ => pow_nonneg (hq1 v) M) fun v _ => pow_le_one₀ (hq1 v) (hq2 v))
  choose c hc1 hc2 using fun i j => SymplecticTransfer.IteratedFiniteDifferences.strong_approx (t i j) (ht i j) T' hε
  let D : Fin n → Fin n → AutomorphicRepresentationsGL.FiniteAdeles₄ F := fun i j => h2 * Xb i j - f (c i j)
  have bD : ∀ i j w, w ∉ S → ‖AutomorphicRepresentationsGL.ev w (D i j)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ Mw w := by
    intro i j w hw
    have e : AutomorphicRepresentationsGL.ev w (D i j) = t i j w - AdelicSymplecticBasics.toV w (c i j) := by
      simp only [D, t, if_neg hw, map_sub]; rfl
    rw [e]
    by_cases hwT : w ∈ T'
    · simp only [Mw, if_pos hwT]; exact (hc1 i j w hwT).trans (hεw w hwT)
    · simp only [Mw, if_neg hwT, pow_zero]; exact hc2 i j w hwT
  have bc : ∀ i j w, w ∈ S → ‖AutomorphicRepresentationsGL.ev w (f (c i j))‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ M := by
    intro i j w hw
    have hwT : w ∈ T' := by simp [hT', hw]
    have := hc1 i j w hwT
    simp only [t, if_pos hw, zero_sub, norm_neg] at this
    exact this.trans (hεw w hwT)
  refine ⟨Matrix.of c - (Matrix.of c)ᴴ, ?_, ?_, ?_⟩
  · rw [conjTranspose_sub, conjTranspose_conjTranspose]; abel
  · intro w hw i j
    have e : f ((Matrix.of c - (Matrix.of c)ᴴ) i j) = f (c i j) - star (f (c j i)) := by
      simp only [Matrix.sub_apply, conjTranspose_apply, of_apply, map_sub, f, ArithmeticGroupCohomology.alg_star]
    rw [e, map_sub]
    exact SymplecticTransfer.norm_sub_le_of_le_local (bc i j w hw) (star_le _ w M (bc j i (cP w) (hS w hw)))
  · intro w hw i j
    have hX' : star (Xb j i) = - Xb i j := by
      have := congrFun (congrFun hX i) j
      simp only [Matrix.add_apply, conjTranspose_apply, Matrix.zero_apply] at this
      linear_combination this
    have e : Xb i j - f ((Matrix.of c - (Matrix.of c)ᴴ) i j) = D i j - star (D j i) := by
      simp only [D, star_sub, star_mul', hs2, hX', Matrix.sub_apply, conjTranspose_apply, of_apply, map_sub,
        f, ArithmeticGroupCohomology.alg_star]
      linear_combination (-(Xb i j)) * h22
    rw [e, map_sub]
    have b1 := bD i j w hw
    have b2 : ‖AutomorphicRepresentationsGL.ev w (star (D j i))‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ Mw w := by
      have := bD j i (cP w) (fun h => hw ((hSc w).1 h))
      rw [hMw] at this
      exact star_le _ w _ this
    have b := SymplecticTransfer.norm_sub_le_of_le_local b1 b2
    split_ifs with hwT
    · have : w ∈ T' := by simp [hT', hwT]
      simpa [Mw, this] using b
    · exact b.trans (pow_le_one₀ (hq1 w) (hq2 w))
end apx
end ConjugateApproximation
end WeightedShifting
end
end
section
open NumberField Matrix Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace UnipotentEntryCongruence
variable {F : Type} [Field F] [NumberField F]
theorem exists_finset_bound_of_finite_adeles {ι : Type} [Fintype ι] (u : ι → AutomorphicRepresentationsGL.FiniteAdeles₄ F) :
    ∃ (T : Finset (Pl F)) (C : ℝ), 1 ≤ C ∧ ∀ w i, ‖AutomorphicRepresentationsGL.ev w (u i)‖ ≤ if w ∈ T then C else 1 := by
  have hev : ∀ᶠ w in Filter.cofinite, ∀ i, ‖AutomorphicRepresentationsGL.ev w (u i)‖ ≤ 1 :=
    Filter.eventually_all.2 fun i => AutomorphicRepresentationsGL.ev_int (u i)
  have hT : {w : Pl F | ¬ ∀ i, ‖AutomorphicRepresentationsGL.ev w (u i)‖ ≤ 1}.Finite := hev
  refine ⟨hT.toFinset, 1 + ∑ w ∈ hT.toFinset, ∑ i, ‖AutomorphicRepresentationsGL.ev w (u i)‖, ?_, fun w i => ?_⟩
  · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  split_ifs with hw
  · refine le_add_of_nonneg_of_le zero_le_one ?_
    exact (Finset.single_le_sum (f := fun j => ‖AutomorphicRepresentationsGL.ev w (u j)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun v => ∑ j, ‖AutomorphicRepresentationsGL.ev v (u j)‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hw)
  · by_contra h
    exact hw (hT.mem_toFinset.2 fun h' => h (h' i))
theorem ent_conj {ι : Type} [Fintype ι] (w : Pl F) (G' Z G : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (C : ℝ) (hC : 0 ≤ C)
    (hG' : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (G' i j)‖ ≤ C) (hG : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (G i j)‖ ≤ C)
    (hZ : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (Z i j)‖ * (C * C) ≤ 1) (i j : ι) : ‖AutomorphicRepresentationsGL.ev w ((G' * Z * G) i j)‖ ≤ 1 := by
  simp only [Matrix.mul_apply, Finset.sum_mul, map_sum, map_mul]
  refine SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one fun l _ => SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one fun k _ => ?_
  rw [norm_mul, norm_mul]
  calc ‖AutomorphicRepresentationsGL.ev w (G' i k)‖ * ‖AutomorphicRepresentationsGL.ev w (Z k l)‖ * ‖AutomorphicRepresentationsGL.ev w (G l j)‖ ≤ C * ‖AutomorphicRepresentationsGL.ev w (Z k l)‖ * C := by
        gcongr
        · exact hG' i k
        · exact hG l j
    _ = ‖AutomorphicRepresentationsGL.ev w (Z k l)‖ * (C * C) := by ring
    _ ≤ 1 := hZ k l
theorem principalCongruence_le_of_level_le (w : Pl F) (n : ℕ) {a b : ℕ} (h : a ≤ b) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n b ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n a := by
  apply Subgroup.closure_mono
  rintro g ⟨h1, h2⟩
  refine ⟨h1, fun i j => (h2 i j).trans (pow_le_pow_of_le_one (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le)
    (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le) h)⟩
theorem principalCongruence_le_integralGL₄ (w : Pl F) (n b : ℕ) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w n b ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin n) :=
  Subgroup.closure_le _ |>.2 fun g hg => hg.1

section U
variable [Rank] [IsCMField F]
open SiegelUnipotentPower SiegelUnipotentShape
theorem integralGL_unip (w : Pl F) (y : UUa F) (u : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (hy : UnitaryLift.mat y = 1 + u) (hu : u * u = 0) (hb : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (u i j)‖ ≤ 1) :
    unitaryLocalComponent w y ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)) := by
  obtain ⟨m1, m2⟩ := pow_mats y u hy hu 1
  rw [pow_one] at m1 m2
  apply component_mem_integralGL_of_norm_le_one
  · intro i j; rw [m1]; exact ent_le w 1 u (fun a b => by rw [Nat.cast_one, one_mul]; exact hb a b) i j
  · intro i j; rw [m2]
    exact ent_le w 1 (-u) (fun a b => by
      rw [Nat.cast_one, one_mul, Matrix.neg_apply, map_neg, norm_neg]; exact hb a b) i j
theorem cmp_sub (w : Pl F) (y : UUa F) (u : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (hy : UnitaryLift.mat y = 1 + u) (a b : Fin (2 * Rank.r)) :
    ((unitaryLocalComponent w y).val - 1) a b = AutomorphicRepresentationsGL.ev w (u (IwahoriModel.VH.ix4.symm a) (IwahoriModel.VH.ix4.symm b)) := by
  rw [← Units.val_one, ← map_one (unitaryLocalComponent w)]
  show AutomorphicRepresentationsGL.ev w (UnitaryLift.mat y _ _) - AutomorphicRepresentationsGL.ev w (UnitaryLift.mat (1 : UUa F) _ _) = _
  rw [← map_sub, hy, mat_one, Matrix.add_apply, add_sub_cancel_left]
theorem mem_principalCongruence_of_sq_eq_zero (w : Pl F) (y : UUa F) (u : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (hy : UnitaryLift.mat y = 1 + u) (hu : u * u = 0) (N : ℕ) (hb : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (u i j)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ N) :
    unitaryLocalComponent w y ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) N := by
  apply Subgroup.subset_closure
  refine ⟨integralGL_unip w y u hy hu fun i j => (hb i j).trans (pow_le_one₀ (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ w).le)
    (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le)), fun a b => ?_⟩
  rw [cmp_sub w y u hy]; exact hb _ _
end U
end UnipotentEntryCongruence
end WeightedShifting
end
end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace WeightedShifting
namespace LeviSectionEntries
variable [Rank] {F : CharactersWithLocalConditions.Fld} [NumberField F] [IsCMField F]
theorem component_entry_blockIndex (w : Pl F) (x : UUq F) (a b : UnitaryLift.EvenUnitaryIndex Rank.r) :
    (unitaryLocalComponent w (rationalToAdelicUnitary₂ F x)).val (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) = AdelicSymplecticBasics.toV w (UnitaryLift.mat x a b) := by
  simp [unitaryLocalComponent, IwahoriModel.VH.reindexGL₃, rationalToAdelicUnitary₂, UnitaryLift.mapH, UnitaryLift.unitaryGroupMap, localComponentGL, AutomorphicRepresentationsGL.ev_alg]
theorem ent_gl (w : Pl F) {N : ℕ} (g : GLq F N) (i j : Fin N) :
    (localComponentGL w (rationalToAdelicGL₅ F N g)).val i j = AdelicSymplecticBasics.toV w (g.val i j) := by
  simp [localComponentGL, rationalToAdelicGL₅, AutomorphicRepresentationsGL.ev_alg]
theorem inv_entry_inr_inr {A : Type} [CommRing A] [StarRing A] {n : ℕ} (x : UnitaryLift.EvenUnitaryGroup n A) (i j : Fin n) :
    UnitaryLift.mat x⁻¹ (.inr i) (.inr j) = star (UnitaryLift.mat x (.inl j) (.inl i)) := by
  have h : UnitaryLift.mat x * UnitaryLift.EvenFormMatrix n A * (UnitaryLift.mat x)ᴴ = UnitaryLift.EvenFormMatrix n A := x.2
  have e : UnitaryLift.mat x⁻¹ = UnitaryLift.EvenFormMatrix n A * (UnitaryLift.mat x)ᴴ * UnitaryLift.EvenFormMatrix n A := by
    refine (Units.inv_eq_of_mul_eq_one_right ?_)
    show UnitaryLift.mat x * _ = 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, UnitaryLift.evenFormMatrix_mul_self]
  rw [e]
  simp [UnitaryLift.EvenFormMatrix, mul_apply, Fintype.sum_sum_type, one_apply]
theorem mem_principalCongruence_iff_cong {w : Pl F} {N m : ℕ} (g : GL (Fin N) (Fv F w)) :
    g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m ↔ SymplecticTransfer.Cong w m g.val ∧ SymplecticTransfer.Cong w m (g⁻¹).val := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact SymplecticTransfer.mem_principalCongruenceSubgroupGL
theorem nrm_star (w : Pl F) (x : F) : ‖AdelicSymplecticBasics.toV w (star x)‖ = ‖AdelicSymplecticBasics.toV (cP w) x‖ := by
  have := UnitaryConverseTheorem.norm_toV_conj w x
  exact this
theorem residueCard_conjPlace₄ (w : Pl F) : SymplecticTransfer.qv (cP w) = SymplecticTransfer.qv w := by
  unfold SymplecticTransfer.qv; rw [ArithmeticGroupCohomology.LatticeHeightProductFormula.absNorm_cPl]
def IsEntrywiseCloseToOne {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl F) (m : ℕ) (M : Matrix ι ι F) : Prop :=
  ∀ i j, ‖AdelicSymplecticBasics.toV w ((M - 1) i j)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m
theorem toCompletion_sub_one_apply₂ {ι : Type} [Fintype ι] [DecidableEq ι] (w : Pl F) (M : Matrix ι ι F) (i j : ι) :
    AdelicSymplecticBasics.toV w ((M - 1) i j) = AdelicSymplecticBasics.toV w (M i j) - (1 : Matrix ι ι (Fv F w)) i j := by
  rw [Matrix.sub_apply, map_sub]; congr 1; by_cases h : i = j <;> simp [one_apply, h]
theorem gl_mem (w : Pl F) {N m : ℕ} (g : GLq F N) :
    localComponentGL w (rationalToAdelicGL₅ F N g) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N m ↔ IsEntrywiseCloseToOne w m g.val ∧ IsEntrywiseCloseToOne w m (g⁻¹).val := by
  rw [mem_principalCongruence_iff_cong, ← map_inv, ← map_inv]
  refine and_congr (forall_congr' fun i => forall_congr' fun j => ?_) (forall_congr' fun i => forall_congr' fun j => ?_) <;>
    rw [toCompletion_sub_one_apply₂, Matrix.sub_apply, ent_gl]
theorem one_apply_blockIndex (a b : UnitaryLift.EvenUnitaryIndex Rank.r) :
    (1 : Matrix (Fin (2 * Rank.r)) (Fin (2 * Rank.r)) (Fv F w)) (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b) =
      (1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) (Fv F w)) a b := by
  simp [one_apply, IwahoriModel.VH.ix4.injective.eq_iff]
theorem mem_principalCongruence_iff_entrywiseClose (w : Pl F) {m : ℕ} (x : UUq F) :
    unitaryLocalComponent w (rationalToAdelicUnitary₂ F x) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) m ↔ IsEntrywiseCloseToOne w m (UnitaryLift.mat x) ∧ IsEntrywiseCloseToOne w m (UnitaryLift.mat x⁻¹) := by
  rw [mem_principalCongruence_iff_cong, ← map_inv, ← map_inv]
  have key : ∀ y : UUq F, SymplecticTransfer.Cong w m (unitaryLocalComponent w (rationalToAdelicUnitary₂ F y)).val ↔ IsEntrywiseCloseToOne w m (UnitaryLift.mat y) := fun y => by
    constructor
    · intro h a b
      have := h (IwahoriModel.VH.ix4 a) (IwahoriModel.VH.ix4 b)
      rw [Matrix.sub_apply, component_entry_blockIndex, one_apply_blockIndex] at this; rw [toCompletion_sub_one_apply₂]; exact this
    · intro h i j
      obtain ⟨a, rfl⟩ := IwahoriModel.VH.ix4.surjective i
      obtain ⟨b, rfl⟩ := IwahoriModel.VH.ix4.surjective j
      rw [Matrix.sub_apply, component_entry_blockIndex, one_apply_blockIndex]; have := h a b; rw [toCompletion_sub_one_apply₂] at this; exact this
  exact and_congr (key x) (key x⁻¹)
theorem isEntrywiseCloseToOne_upperLeftBlock {w : Pl F} {m : ℕ} (P : Matrix (Fin Rank.r) (Fin Rank.r) F) (x : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F)
    (e : ∀ i j, P i j = x (.inl i) (.inl j)) (h : IsEntrywiseCloseToOne w m x) : IsEntrywiseCloseToOne w m P := fun i j => by
  have : (P - 1) i j = (x - 1) (.inl i) (.inl j) := by
    rw [Matrix.sub_apply, Matrix.sub_apply, e]; by_cases hij : i = j <;> simp [one_apply, hij]
  rw [this]; exact h _ _
theorem isEntrywiseCloseToOne_conjPlace_of_star {w : Pl F} {m : ℕ} (P : Matrix (Fin Rank.r) (Fin Rank.r) F) (x : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) F)
    (e : ∀ i j, star (P i j) = x (.inr j) (.inr i)) (h : IsEntrywiseCloseToOne w m x) : IsEntrywiseCloseToOne (cP w) m P := fun i j => by
  rw [← nrm_star, residueCard_conjPlace₄]
  have : star ((P - 1) i j) = (x - 1) (.inr j) (.inr i) := by
    rw [Matrix.sub_apply, Matrix.sub_apply, star_sub, e]; by_cases hij : i = j <;> simp [one_apply, hij, eq_comm]
  rw [this]; exact h _ _
theorem blk (w : Pl F) {a : ℕ} (prq : siegel F →* GLq F Rank.r) (hp : IsSiegelProjection prq) (δ : UUq F) (hδ : δ ∈ siegel F)
    (h : unitaryLocalComponent w (rationalToAdelicUnitary₂ F δ) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) a) :
    localComponentGL w (rationalToAdelicGL₅ F Rank.r (prq ⟨δ, hδ⟩)) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w Rank.r a ∧
      localComponentGL (cP w) (rationalToAdelicGL₅ F Rank.r (prq ⟨δ, hδ⟩)) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ (cP w) Rank.r a := by
  rw [mem_principalCongruence_iff_entrywiseClose] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : ∀ i j, (prq ⟨δ, hδ⟩).val i j = UnitaryLift.mat δ (.inl i) (.inl j) := hp _
  have e2 : ∀ i j, ((prq ⟨δ, hδ⟩)⁻¹).val i j = UnitaryLift.mat δ⁻¹ (.inl i) (.inl j) := fun i j => by
    rw [← map_inv]; exact hp _ i j
  refine ⟨(gl_mem w _).2 ⟨isEntrywiseCloseToOne_upperLeftBlock _ _ e1 h1, isEntrywiseCloseToOne_upperLeftBlock _ _ e2 h2⟩, (gl_mem (cP w) _).2 ⟨isEntrywiseCloseToOne_conjPlace_of_star _ _ ?_ h2, isEntrywiseCloseToOne_conjPlace_of_star _ _ ?_ h1⟩⟩
  · intro i j; rw [e1, inv_entry_inr_inr]
  · intro i j; rw [e2, ← inv_entry_inr_inr, inv_inv]
theorem matrix_leviEmbedding₂ (g : GLq F Rank.r) : UnitaryLift.mat (UnitaryLift.mH (n := Rank.r) g) = fromBlocks g.val 0 0 (g⁻¹).valᴴ := rfl
theorem isEntrywiseCloseToOne_leviEmbedding {w : Pl F} {a : ℕ} (g : GLq F Rank.r) (h1 : IsEntrywiseCloseToOne w a g.val) (h4 : IsEntrywiseCloseToOne (cP w) a (g⁻¹).val) :
    IsEntrywiseCloseToOne w a (UnitaryLift.mat (UnitaryLift.mH (n := Rank.r) g)) := by
  have z : (0 : ℝ) ≤ (SymplecticTransfer.qv w)⁻¹ ^ a := pow_nonneg (inv_nonneg.2 (by unfold SymplecticTransfer.qv; exact Nat.cast_nonneg _)) _
  rw [matrix_leviEmbedding₂]
  intro i j
  rw [← fromBlocks_one, Matrix.sub_apply]
  rcases i with i | i <;> rcases j with j | j
  · simpa [Matrix.sub_apply] using h1 i j
  · simpa using z
  · simpa using z
  · have := h4 j i
    rw [residueCard_conjPlace₄, ← nrm_star] at this
    have e : star (((g⁻¹).val - 1) j i) = ((g⁻¹).valᴴ - 1) i j := by
      rw [Matrix.sub_apply, Matrix.sub_apply, star_sub, conjTranspose_apply]
      by_cases hij : i = j <;> simp [one_apply, hij, eq_comm]
    rw [e] at this
    simpa [Matrix.sub_apply] using this
theorem diag (w : Pl F) {a : ℕ} (g : GLq F Rank.r) (h1 : IsEntrywiseCloseToOne w a g.val) (h2 : IsEntrywiseCloseToOne w a (g⁻¹).val)
    (h3 : IsEntrywiseCloseToOne (cP w) a g.val) (h4 : IsEntrywiseCloseToOne (cP w) a (g⁻¹).val) :
    unitaryLocalComponent w (rationalToAdelicUnitary₂ F (UnitaryLift.mH (n := Rank.r) g)) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) a := by
  rw [mem_principalCongruence_iff_entrywiseClose]
  refine ⟨isEntrywiseCloseToOne_leviEmbedding g h1 h4, ?_⟩
  rw [← map_inv]
  exact isEntrywiseCloseToOne_leviEmbedding g⁻¹ h2 (by rwa [inv_inv])
theorem lvl {w : Pl F} {N a b : ℕ} {x : GL (Fin N) (Fv F w)} (h : x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N a) (hb : b ≤ a) : x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N b := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at *; exact SymplecticTransfer.principalCongruenceSubgroupGL_anti hb h
theorem mem_integralGLSubgroup_of_mem_congruenceLevel {w : Pl F} {N a : ℕ} {x : GL (Fin N) (Fv F w)} (h : x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N a) : x ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) := by
  have := lvl h (Nat.zero_le a)
  rwa [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, SymplecticTransfer.principalCongruenceSubgroupGL_zero] at this
theorem conj_mem_principalCongruence₃ {w : Pl F} {N a : ℕ} {h x : GL (Fin N) (Fv F w)} (hh : h ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N)) (hx : x ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N a) :
    h * x * h⁻¹ ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w N a := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at *; exact SymplecticTransfer.principalCongruenceSubgroupGL_conj hh hx
theorem mem_unitaryCongruenceSubgroup_iff₂ {S : Finset (Pl F)} {J : ∀ w : Pl F, Subgroup (GL (Fin (2 * Rank.r)) (Fv F w))} {x : UUq F} :
    x ∈ unitaryCongruenceSubgroup S J ↔ ∀ w ∈ S, unitaryLocalComponent w (rationalToAdelicUnitary₂ F x) ∈ J w := by
  simp [unitaryCongruenceSubgroup, Subgroup.mem_iInf]
theorem mem_cong {S : Finset (Pl F)} {m : Pl F → ℕ} {g : GLq F Rank.r} :
    g ∈ cong Rank.r S m ↔ ∀ w ∈ S, localComponentGL w (rationalToAdelicGL₅ F Rank.r g) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w Rank.r (m w) := by
  simp [cong, Subgroup.mem_iInf]
theorem leviEmbedding_mem_siegel₂ (g : GLq F Rank.r) : UnitaryLift.mH (n := Rank.r) g ∈ siegel F := by
  show (UnitaryLift.mat (UnitaryLift.mH (n := Rank.r) g)).toBlocks₂₁ = 0
  simp [UnitaryLift.mH, UnitaryLift.mkU, UnitaryLift.mat]
theorem siegelProjection_leviEmbedding₂ (prq : siegel F →* GLq F Rank.r) (hp : IsSiegelProjection prq) (g : GLq F Rank.r) : prq ⟨_, leviEmbedding_mem_siegel₂ g⟩ = g := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [hp]
  simp [UnitaryLift.mH, UnitaryLift.mkU, UnitaryLift.mat]
theorem leviEmbedding_mem_principalCongruence₂ (w : Pl F) {a b c : ℕ} (g : GLq F Rank.r) (h1 : localComponentGL w (rationalToAdelicGL₅ F Rank.r g) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w Rank.r a)
    (h2 : localComponentGL (cP w) (rationalToAdelicGL₅ F Rank.r g) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ (cP w) Rank.r b) (ha : c ≤ a) (hb : c ≤ b) :
    unitaryLocalComponent w (rationalToAdelicUnitary₂ F (UnitaryLift.mH (n := Rank.r) g)) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (2 * Rank.r) c := by
  obtain ⟨b1, b2⟩ := (gl_mem w g).1 (lvl h1 ha)
  obtain ⟨b3, b4⟩ := (gl_mem (cP w) g).1 (lvl h2 hb)
  exact diag w g b1 b2 b3 b4
end LeviSectionEntries
end WeightedShifting
end
end
