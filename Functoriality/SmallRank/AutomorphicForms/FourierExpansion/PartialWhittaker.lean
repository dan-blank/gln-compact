import Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.Abstract
import Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.GeneralLinear
import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.Main
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals CellEstimates.MirabolicSeriesAndConstantTerms
open SymplecticTransfer.IteratedFiniteDifferences (AA)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {b c : Fin n}
  {χ : AddChar (AA F S0) ℂ} {Φ : GG F S0 n → ℂ}
variable (F S0 n) in
def νV (k : ℕ) : Measure (ColumnUnipotentRadical n F S0 k) := (e1Quot (F := F) (S0 := S0) (wV n k)).choose
variable (F S0 n) in
def UnipotentColumnFundamentalDomain (k : ℕ) : Set (ColumnUnipotentRadical n F S0 k) := (e1Quot (F := F) (S0 := S0) (wV n k)).choose_spec.choose
theorem qV (k : ℕ) : IsQ (ΓL F S0 (Fin n)) (ColumnUnipotentRadical n F S0 k) (νV n F S0 k) (UnipotentColumnFundamentalDomain n F S0 k) :=
  (e1Quot (F := F) (S0 := S0) (wV n k)).choose_spec.choose_spec.1
def PartialWhittakerFunction (χ : AddChar (AA F S0) ℂ) (k : ℕ) (Φ : GG F S0 n → ℂ) (g : GG F S0 n) : ℂ :=
  ∫ u in UnipotentColumnFundamentalDomain n F S0 k, Φ (u.1 * g) * conj (χ (sA u.1)) ∂νV n F S0 k
def Aut (Φ : GG F S0 n → ℂ) : Prop := Continuous Φ ∧ ∀ γ g, Φ (rationalToAdelicGL₃ γ * g) = Φ g
def Cusp (Φ : GG F S0 n → ℂ) : Prop := ∀ b : Fin n, (∃ c, b < c) → ∀ ν E,
  IsQ (ΓL F S0 (Fin n)) (adelicUnipotentRadicalGL F S0 (Fin n) (CuspFormDecay.wc b)) ν E → ∀ g, ∫ u in E, Φ (u.1 * g) ∂ν = 0
theorem sA_one : sA (1 : GG F S0 n) = 0 := by
  simpa using sA_mul (one_mem (ColumnUnipotentRadical n F S0 0)) (one_mem (ColumnUnipotentRadical n F S0 0))
instance secondCountable_adelicGL : SecondCountableTopology (GG F S0 n) := inferInstanceAs (SecondCountableTopology (_ × _))
instance firstCountable_adelicGL : FirstCountableTopology (GG F S0 n) := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
theorem W_cont (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Continuous Φ) (k) : Continuous (PartialWhittakerFunction χ k Φ) :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.cont (qV k) ((hΦ.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)).mul
    (Complex.continuous_conj.comp (h.cont.comp (sA_cont.comp (continuous_subtype_val.comp continuous_snd)))))
theorem whittakerIntegrand_rational_mul (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) {k k'} (g) : ∀ γ ∈ ΓL F S0 (Fin n), γ ∈ ColumnUnipotentRadical n F S0 k → ∀ u ∈ ColumnUnipotentRadical n F S0 k',
    Φ (γ * u * g) * conj (χ (sA (γ * u))) = Φ (u * g) * conj (χ (sA u)) := fun γ a d u hu => by
  obtain ⟨δ, rfl⟩ := mem_ΓL.1 a
  rw [mul_assoc, hΦ.2, sA_mul d hu, sA_rat, AddChar.map_add_eq_mul, h.rat, one_mul]
theorem W_V (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) {k} {v} (hv : v ∈ ColumnUnipotentRadical n F S0 k) (g) : PartialWhittakerFunction χ k Φ (v * g) = χ (sA v) * PartialWhittakerFunction χ k Φ g := by
  rw [PartialWhittakerFunction, PartialWhittakerFunction, ← (qV k).integral_mul_right (f := fun u => Φ (u.1 * g) * conj (χ (sA u.1)))
    (fun γ a u => whittakerIntegrand_rational_mul h hΦ g _ a γ.2 _ u.2) ⟨v, hv⟩, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [Subgroup.coe_mul, sA_mul u.2 hv, AddChar.map_add_eq_mul, map_mul, mul_assoc]
  have : χ (sA v) * conj (χ (sA v)) = 1 := by rw [Complex.mul_conj', h.nrm]; simp
  linear_combination (-Φ (u.1 * (v * g)) * conj (χ (sA u.1))) * this
theorem W_top (Φ : GG F S0 n → ℂ) : PartialWhittakerFunction χ n Φ = Φ := funext fun g => by
  have := (qV (F := F) (S0 := S0) (n := n) n).prob
  have e : ∀ u : ColumnUnipotentRadical n F S0 n, u.1 = 1 := fun u => Prod.ext
    (Units.ext (Matrix.ext fun i j => by rw [(mem_columnUnipotentRadical_iff.1 u.2).1 i j (.inr j.2)]; simp [one_apply, eq_comm]))
    (Units.ext (Matrix.ext fun i j => by rw [(mem_columnUnipotentRadical_iff.1 u.2).2 i j (.inr j.2)]; simp [one_apply, eq_comm]))
  have : sA (1 : GG F S0 n) = 0 := sA_one
  simp [PartialWhittakerFunction, e, this]
theorem W_conj (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) {k} {γ : GL (Fin n) F} (hγ : γ ∈ rowGrp n k F) (g) :
    PartialWhittakerFunction χ k Φ (rationalToAdelicGL₃ γ * g) = ∫ u in UnipotentColumnFundamentalDomain n F S0 k, Φ (u.1 * g) *
      conj (χ (sA (rationalToAdelicGL₃ γ * u.1 * (rationalToAdelicGL₃ γ)⁻¹))) ∂νV n F S0 k := by
  rw [PartialWhittakerFunction, ← (qV k).integral_conj (qV k) (g := rationalToAdelicGL₃ γ) (fun u => ⟨(inR_rat hγ).conj, fun e => by
      simpa [mul_assoc] using (inR_rat hγ).inv.conj e⟩) (fun u _ => conj_mem_iff (mem_ΓL.2 ⟨γ, rfl⟩) u)
    (f := fun u => Φ (u * (rationalToAdelicGL₃ γ * g)) * conj (χ (sA u))) (whittakerIntegrand_rational_mul h hΦ _)]
  simp only [mul_assoc, inv_mul_cancel_left, hΦ.2]
theorem W_N (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) {k k'} {γ : GL (Fin n) F} (hγ : (rationalToAdelicGL₃ γ : GG F S0 n) ∈ ColumnUnipotentRadical n F S0 k') (g) :
    PartialWhittakerFunction χ k Φ (rationalToAdelicGL₃ γ * g) = PartialWhittakerFunction χ k Φ g := by
  rw [W_conj h hΦ (rat_N hγ), PartialWhittakerFunction]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have a := columnUnipotentRadical_antitone (Nat.zero_le _) hγ
  have a2 := columnUnipotentRadical_antitone (Nat.zero_le _) u.2
  have e := sA_mul (inv_mem a) a
  have : sA (1 : GG F S0 n) = 0 := sA_one
  rw [inv_mul_cancel, this] at e
  simp only
  rw [sA_mul (mul_mem a a2) (inv_mem a), sA_mul a a2]
  congr 3; linear_combination -e
def ψ' (χ : AddChar (AA F S0) ℂ) (b c : Fin n) (ξ : IndexBelow c → F) (u : GG F S0 n) : ℂ :=
  χ (sA u - en u b c) * ch χ ξ (pc c u)
theorem W_coef (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) {γ : GL (Fin n) F} (hγ : γ ∈ rowGrp n c F) (g) :
    PartialWhittakerFunction χ c Φ (rationalToAdelicGL₃ γ * g) = ∫ u in UnipotentColumnFundamentalDomain n F S0 c, Φ (u.1 * g) * conj (ψ' χ b c (row b c γ) u.1) ∂νV n F S0 c := by
  rw [W_conj h hΦ hγ]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [sA_conj hbc hγ u.2, AddChar.map_add_eq_mul]; rfl
theorem W_row (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) {γ : GL (Fin n) F} (hγ : γ ∈ rowGrp n b F) (g) :
    PartialWhittakerFunction χ (b + 1) Φ (rationalToAdelicGL₃ γ * g) = PartialWhittakerFunction χ (b + 1) Φ g := by
  by_cases e : (b : ℕ) + 1 < n
  · have hbc : ((⟨b + 1, e⟩ : Fin n) : ℕ) = b + 1 := rfl
    have h1 := row_le (Nat.le_succ _) hγ
    have := W_coef h hΦ hbc (one_mem _) g
    rw [rationalGL_one, one_mul, ← (row_one hbc h1).2 hγ] at this
    exact (W_coef h hΦ hbc h1 g).trans this.symm
  · rw [show (b : ℕ) + 1 = n by have := b.2; omega, W_top, hΦ.2]
def hh (χ : AddChar (AA F S0) ℂ) (Φ : GG F S0 n → ℂ) (b c : Fin n) (g : GG F S0 n) (x : IndexBelow c → AA F S0) : ℂ :=
  PartialWhittakerFunction χ (c + 1) Φ (sc b c x * g)
theorem sc_add (x y : IndexBelow c → AA F S0) : sc b c (x + y) = sc b c x * sc b c y := by
  rw [sc, sc, sc, ← CuspFormDecay.adelicUnipotent_add₂]; congr 1; funext p; simp only [Pi.add_apply]; split_ifs <;> simp
theorem periodic_partialWhittakerFunction_column (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) (g) : Per (hh χ Φ b c g) := by
  refine ⟨(W_cont h hΦ.1 _).comp (sc_cont.mul continuous_const), fun q x => ?_⟩
  obtain ⟨γ, e⟩ : ∃ γ, (sc b c fun i => toA F S0 (q i)) = rationalToAdelicGL₃ γ := by
    refine ⟨_, Eq.trans ?_ (CuspFormDecay.adelicUnipotent_rational₂ (c := b) fun p => if h : (p.1 : ℕ) < c then q ⟨p.1, h⟩ else 0)⟩
    rw [sc]; congr 1; funext p
    split_ifs
    · rfl
    · exact (map_zero _).symm
  have m := sc_mem hbc fun i => toA F S0 (q i)
  rw [e] at m
  rw [hh, sc_add, mul_assoc, e, W_N h hΦ m, hh]
theorem entry_mul_of_mem_columnUnipotentRadical (hbc : (c : ℕ) = b + 1) {u v : GG F S0 n} (hu : u ∈ ColumnUnipotentRadical n F S0 c) (hv : v ∈ ColumnUnipotentRadical n F S0 c) :
    en (u * v) b c = en u b c + en v b c := congrFun (columnProjection_mul hu hv) ⟨b, by omega⟩
theorem ψ'_mul (hbc : (c : ℕ) = b + 1) (ξ) {u v : GG F S0 n} (hu : u ∈ ColumnUnipotentRadical n F S0 c) (hv : v ∈ ColumnUnipotentRadical n F S0 c) :
    ψ' χ b c ξ (u * v) = ψ' χ b c ξ u * ψ' χ b c ξ v := by
  rw [ψ', ψ', ψ', sA_mul hu hv, entry_mul_of_mem_columnUnipotentRadical hbc hu hv, columnProjection_mul hu hv, ch_add_right, add_sub_add_comm, AddChar.map_add_eq_mul]
  ring
theorem ψ'_succ (hbc : (c : ℕ) = b + 1) (ξ) {u : GG F S0 n} (hu : u ∈ ColumnUnipotentRadical n F S0 (c + 1)) :
    ψ' χ b c ξ u = χ (sA u) := by
  have : en u b c = 0 := congrFun (columnProjection_eq_zero hu) ⟨b, by omega⟩
  simp [ψ', this, columnProjection_eq_zero hu, ch]
theorem fac (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) {u} (hu : u ∈ ColumnUnipotentRadical n F S0 c) (g) :
    PartialWhittakerFunction χ (c + 1) Φ (u * g) = ψ' χ b c 0 u * hh χ Φ b c g (pc c u) := by
  have m := sc_mem hbc (pc c u)
  have m1 := mul_mem hu (inv_mem m)
  have e : u = u * (sc b c (pc c u))⁻¹ * sc b c (pc c u) := by simp
  have m2 : u * (sc b c (pc c u))⁻¹ ∈ ColumnUnipotentRadical n F S0 (c + 1) := mem_succ m1 (by
    have := columnProjection_mul m1 m
    rw [← e, columnProjection_columnSection hbc] at this
    exact left_eq_add.1 (this.trans (add_comm _ _)))
  have e2 : ψ' χ b c 0 (sc b c (pc c u)) = 1 := by
    rw [ψ', superdiagonalSum_eq_entry_of_mem_radical hbc (show sc b c (pc c u) ∈ _ from CuspFormDecay.adelicUnipotent_mem_radical₂ _)]; simp [ch_zero_left]
  conv_lhs => rw [e, mul_assoc, W_V h hΦ m2]
  conv_rhs => rw [e, ψ'_mul hbc _ m1 m, e2, ψ'_succ hbc _ m2, ← e, mul_one, hh]
def cf (χ : AddChar (AA F S0) ℂ) (Φ : GG F S0 n → ℂ) (b c : Fin n) (g : GG F S0 n) (ξ : IndexBelow c → F) : ℂ :=
  ∫ u in UnipotentColumnFundamentalDomain n F S0 c, conj (ch χ ξ (pc c u.1)) * hh χ Φ b c g (pc c u.1) ∂νV n F S0 c
theorem ψ'_cont (h : IsNondegenerateAdeleCharacter₂ χ) (ξ) : Continuous (ψ' χ b c ξ) :=
  (h.cont.comp (sA_cont.sub (continuous_adelicEntry _ _))).mul ((h.continuous_ch₄ ξ).comp (continuous_pi fun _ => continuous_adelicEntry _ _))
theorem ψ'_rat (h : IsNondegenerateAdeleCharacter₂ χ) (ξ) (γ : GL (Fin n) F) : ψ' χ b c ξ (rationalToAdelicGL₃ γ) = 1 := by
  rw [ψ', sA_rat, show en (rationalToAdelicGL₃ γ : GG F S0 n) b c = toA F S0 (γ.val b c) from rfl, ← map_sub, h.rat, one_mul]
  exact h.ch_toA_eq_one ξ fun i => γ.val i.1 c
theorem inv1 (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) (ξ g) : ∀ γ ∈ ΓL F S0 (Fin n), γ ∈ ColumnUnipotentRadical n F S0 c →
    ∀ u ∈ ColumnUnipotentRadical n F S0 c, Φ (γ * u * g) * conj (ψ' χ b c ξ (γ * u)) = Φ (u * g) * conj (ψ' χ b c ξ u) :=
  fun γ a d u hu => by
  obtain ⟨δ, rfl⟩ := mem_ΓL.1 a
  rw [mul_assoc, hΦ.2, ψ'_mul hbc _ d hu, ψ'_rat h, one_mul]
theorem coef_eq (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) (g ξ) :
    ∫ u in UnipotentColumnFundamentalDomain n F S0 c, Φ (u.1 * g) * conj (ψ' χ b c ξ u.1) ∂νV n F S0 c = cf χ Φ b c g ξ := by
  rw [avg (isClosed_adelicRadicalGL _) (isClosed_adelicRadicalGL _) (columnUnipotentRadical_antitone (Nat.le_succ c)) (fun x hx u hu => (inR_V hx).conj hu)
    (qV (c + 1)) (qV c) (D := fun z => Φ (z * g) * conj (ψ' χ b c ξ z))
    ((hΦ.1.comp (continuous_mul_const g)).mul (Complex.continuous_conj.comp (ψ'_cont h ξ))) (inv1 h hΦ hbc ξ g)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have e : ∀ e : ColumnUnipotentRadical n F S0 (c + 1), Φ (e.1 * z.1 * g) * conj (ψ' χ b c ξ (e.1 * z.1)) =
      Φ (e.1 * (z.1 * g)) * conj (χ (sA e.1)) * conj (ψ' χ b c ξ z.1) := fun e => by
    rw [ψ'_mul hbc _ (columnUnipotentRadical_antitone (Nat.le_succ _) e.2) z.2, ψ'_succ hbc _ e.2, map_mul, mul_assoc, mul_assoc]
  simp only [e]
  rw [integral_mul_const]
  have := fac h hΦ hbc z.2 g
  rw [PartialWhittakerFunction] at this
  rw [this]
  have k : χ (sA z.1 - en z.1 b c) * conj (χ (sA z.1 - en z.1 b c)) = 1 := by rw [Complex.mul_conj', h.nrm]; simp
  simp only [ψ', ch_zero_left, map_mul]
  linear_combination (hh χ Φ b c g (pc c z.1) * conj (ch χ ξ (pc c z.1))) * k
theorem fourierCoeff_row_eq_partialWhittakerFunction (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) (hbc : (c : ℕ) = b + 1) {γ : GL (Fin n) F} (hγ : γ ∈ rowGrp n c F) (g) :
    cf χ Φ b c g (row b c γ) = PartialWhittakerFunction χ c Φ (rationalToAdelicGL₃ γ * g) := by rw [W_coef h hΦ hbc hγ, coef_eq h hΦ hbc]
def Rep (k : ℕ) (R : Set (GL (Fin n) F)) : Prop :=
  (∀ r ∈ R, r ∈ rowGrp n k F) ∧ ∀ p ∈ rowGrp n k F, ∃! r, r ∈ R ∧ p * r⁻¹ ∈ rowGrp n 0 F
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red AdelicThetaCover
open SymplecticTransfer.IteratedFiniteDifferences (adeleFinitePart)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
theorem down {x : Fin n → ℝ} {M : ℝ} (hM : 1 ≤ M) (h : ∀ b c : Fin n, (c : ℕ) = b + 1 → x b ≤ M * x c)
    (hl : ∀ i : Fin n, (i : ℕ) + 1 = n → x i ≤ M) (i : Fin n) : x i ≤ M ^ n := by
  have : ∀ d, ∀ i : Fin n, (i : ℕ) + d + 1 = n → x i ≤ M ^ (d + 1) := fun d => by
    induction d with
    | zero => exact fun i e => by simpa using hl i e
    | succ d ih => exact fun i e => (h i ⟨i + 1, by omega⟩ rfl).trans (by
        rw [pow_succ']; exact mul_le_mul_of_nonneg_left (ih _ (by simp; omega)) (by linarith))
  exact (this (n - 1 - i) i (by have := i.2; omega)).trans (pow_le_pow_right₀ hM (by have := i.2; omega))
theorem sum_count {X : Type} {h : X → ℝ} (h0 : ∀ x, 0 < h x) {C : ℝ} {e : ℕ}
    (hc : ∀ A : ℝ, 1 ≤ A → {x | h x ≤ A}.Finite ∧ (Set.ncard {x | h x ≤ A} : ℝ) ≤ C * A ^ e) :
    Summable fun x => (h x ^ (e + 2))⁻¹ := by
  classical
  have s : Summable fun j : ℕ => C * 2 ^ (e + 2) * ((j : ℝ) ^ 2)⁻¹ := (Real.summable_nat_pow_inv.2 one_lt_two).mul_left _
  have C0 : 0 ≤ C := by simpa using (Nat.cast_nonneg _).trans (hc 1 le_rfl).2
  rw [← (hc 1 le_rfl).1.summable_compl_iff]
  refine summable_of_sum_le (c := ∑' j : ℕ, C * 2 ^ (e + 2) * ((j : ℝ) ^ 2)⁻¹) (fun x => inv_nonneg.2 (pow_pos (h0 _) _).le)
    fun u => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => ⌈h x.1⌉₊) (t := u.image fun x => ⌈h x.1⌉₊)
    fun x hx => Finset.mem_image_of_mem _ hx]
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) (s.sum_le_tsum _ fun j _ => by positivity)
  obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hj
  have j1 : (1 : ℝ) ≤ j := by exact_mod_cast hy ▸ Nat.one_le_ceil_iff.2 (h0 _)
  refine (Finset.sum_le_card_nsmul _ _ (((j / 2 : ℝ) ^ (e + 2))⁻¹) fun x hx => ?_).trans ?_
  · have a := Nat.ceil_lt_add_one (h0 x.1).le
    rw [(Finset.mem_filter.1 hx).2] at a
    have b : 1 < h x.1 := not_le.1 x.2
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) _)
  · have : ((u.filter fun x => ⌈h x.1⌉₊ = j).card : ℝ) ≤ C * j ^ e := by
      refine le_trans (Nat.cast_le.2 ?_) (hc j j1).2
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard_of_injOn Subtype.val (fun x hx => by
        have := (Finset.mem_filter.1 hx).2
        show h x.1 ≤ j
        rw [← this]; exact Nat.le_ceil _) Subtype.val_injective.injOn (hc j j1).1
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq ?_
    rw [div_pow]; field_simp; ring
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red AdelicThetaCover EisensteinContinuation.K LocalHarmonicAnalysis.CuspFormDecay
open CellEstimates.MirabolicSeriesAndConstantTerms (elem rowGrp Col)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {b c : Fin n}
  {Φ : GG F S0 n → ℂ} {χ : AddChar (AA F S0) ℂ}
def Good (Φ : GG F S0 n → ℂ) : Prop := (∀ᶠ y in 𝓝 (1 : GG F S0 n), pI y.1 = 1 → ∀ g, Φ (g * y) = Φ g) ∧
  ∀ j : ℕ, ∃ B ε0 : ℝ, 0 ≤ B ∧ 0 < ε0 ∧ ∀ g (ε : ℝ) (l : List (GG F S0 n)), 0 ≤ ε → ε ≤ ε0 → l.length = j →
    (∀ y ∈ l, y ∈ ArchimedeanSubgroupGL _ F S0 ∧ dL y⁻¹ ≤ ε) → ‖IteratedDifference₅ (l.map fun y u => u * y) (fun y => Φ (g * y)) 1‖ ≤ B * ε ^ j
theorem Good.W (h : IsNondegenerateAdeleCharacter₂ χ) (hc : Continuous Φ) (hΦ : Good Φ) (k) : Good (PartialWhittakerFunction χ k Φ) := by
  refine ⟨hΦ.1.mono fun y hy h1 g => by simp only [PartialWhittakerFunction, ← mul_assoc, hy h1], fun j => ?_⟩
  obtain ⟨B, ε0, B0, e0, H⟩ := hΦ.2 j
  refine ⟨B, ε0, B0, e0, fun g ε l a1 a2 a3 a4 => ?_⟩
  simp only [PartialWhittakerFunction]
  rw [(iteratedDifference_integral (k := fun y (u : ColumnUnipotentRadical n F S0 k) => Φ (u.1 * (g * y)) * conj (χ (sA u.1))) (fun y => (qV k).integrableOn ((hc.comp (continuous_subtype_val.mul continuous_const)).mul
    (Complex.continuous_conj.comp (h.cont.comp (sA_cont.comp continuous_subtype_val))))) _ 1).2]
  refine ConstantTermBlocks.SymplecticTransfer.IsQ.norm_le (qV k) (.of_forall fun u => ?_)
  simp only [← mul_assoc]
  rw [iteratedDifference_mul_const (f := fun y => Φ (u.1 * g * y)), norm_mul, Complex.norm_conj, h.nrm, mul_one]
  exact H _ ε l a1 a2 a3 a4
def el (hbc : (c : ℕ) = b + 1) (x : AA F S0) : GL (Fin n) (AA F S0) := elem (p := b) (q := c) (Fin.lt_def.2 (by omega)) x
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red AdelicThetaCover EisensteinContinuation.K LocalHarmonicAnalysis.CuspFormDecay
open CellEstimates.MirabolicSeriesAndConstantTerms (elem rowGrp Col NN map_rowGrp)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
  {Φ : GG F S0 n → ℂ} {χ : AddChar (AA F S0) ℂ}
variable [NeZero n] {l : GeneralLinearMeasureData F S0 (Fin n)} {φ : NormOneAdelicGL F S0 n → ℂ}
theorem lastBasis_vecMul_eq_iff {p : GL (Fin n) F} : eA n F ᵥ* p.val = eA n F ↔ p ∈ rowGrp n (n - 1) F := by
  have hn := NeZero.pos n
  let l : Fin n := ⟨n - 1, by omega⟩
  have e : ∀ j, (eA n F ᵥ* p.val) j = p.val l j := fun j => by
    rw [vecMul, dotProduct, Finset.sum_eq_single l (fun i _ hi => by
      rw [eA, if_neg fun e => hi (Fin.ext (by simp only [l]; omega)), zero_mul]) (by simp), eA,
      if_pos (by simp only [l]; omega), one_mul]
  have k : ∀ j : Fin n, (j : ℕ) + 1 = n ↔ j = l := fun j => by rw [Fin.ext_iff]; simp only [l]; omega
  refine ⟨fun h i j hi _ => ?_, fun h => funext fun j => ?_⟩
  · obtain rfl : i = l := Fin.ext (by have := i.2; simp only [l]; omega)
    rw [← e, h, eA]; simp only [k]
  · rw [e, h l j le_rfl (Fin.le_def.2 (by have := j.2; simp only [l]; omega)), eA]; simp only [k]
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red EisensteinContinuation.L SymplecticTransfer.AbstractUnfolding
open CellEstimates.MirabolicSeriesAndConstantTerms (rowGrp Col NN map_rowGrp)
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] {Γ Δ V U' : Subgroup H} [Countable Δ] {μ : Measure H}
  [μ.IsMulLeftInvariant] [SFinite μ] {D : Set H}
theorem lintegral_average_fundamentalDomain [LocallyCompactSpace V] (hD : IsFundamentalDomain Δ D μ) {ν E} (q : IsQ Δ V ν E)
    (hn : ∀ δ ∈ Δ, ∀ u, u ∈ V ↔ δ * u * δ⁻¹ ∈ V) {f : H → ℝ≥0∞} (hm : Measurable f)
    (hf : ∀ δ ∈ Δ, ∀ z, f (δ * z) = f z) : ∫⁻ z in D, ∫⁻ e in E, f (e.1 * z) ∂ν ∂μ = ∫⁻ z in D, f z ∂μ := by
  obtain ⟨D0, m0, e0, hD0⟩ := fd_meas hD
  rw [← setLIntegral_congr e0, ← setLIntegral_congr e0]
  have := q.1
  have := q.isRight
  have : ν.IsInvInvariant := haar_inv_of_right ν
  obtain ⟨κ, r, hr⟩ := PoincareSeriesBound.exists_repsOf Δ V
  have := hr.countable
  set g := D0.indicator f with hg
  have gm : Measurable g := hm.indicator m0
  rw [← lintegral_indicator m0 f, ← unfold_lint hD0 q.2.1 q.2.2.1 hr gm]
  have a2 : ∀ᵐ y ∂μ, ∀ᵐ e ∂ν, ∃! δ : Δ, δ • (e.1 * y) ∈ D0 := by
    obtain ⟨B, b1, b2, b3⟩ := exists_measurable_superset_of_null (ae_iff.1 (ae_unique hD0))
    have hc : Continuous fun p : H × V => p.2.1 * p.1 := by fun_prop
    have : ∀ᵐ y ∂μ, ∀ᵐ e ∂ν, e.1 * y ∉ B := by
      rw [Measure.ae_ae_comm (p := fun (y : H) (e : V) => e.1 * y ∉ B) (hc.measurable b2.compl)]
      exact ae_of_all _ fun e => (measurePreserving_mul_left μ e.1).quasiMeasurePreserving.ae
        (measure_eq_zero_iff_ae_notMem.1 b3)
    filter_upwards [this] with y hy
    filter_upwards [hy] with e he
    exact by_contra fun h => he (b1 h)
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae a2] with y h2
  have cm : ∀ δ : H, Measurable fun e : V => g (δ * (e.1 * y)) := fun δ => gm.comp (by fun_prop)
  have l1 : ∀ k, ∫⁻ x, g (x.1 * (r k * y)) ∂ν =
      ∑' δ : Δ.subgroupOf V, ∫⁻ e in E, g (δ.1.1 * r k * (e.1 * y)) ∂ν := fun k => by
    have q' := q.iso (Γ' := Δ) (conjSubgroupEquiv₂ (r k) (hn _ (hr.1 k))) fun u => conj_mem_iff (hr.1 k) _
    have p2 := q'.meas_eq q
    let φ := (conjSubgroupEquiv₂ (r k) (hn _ (hr.1 k))).toHomeomorph
    have p3 : IsFundamentalDomain (Δ.subgroupOf V) (φ '' E) ν := p2 ▸ q'.2.1
    rw [p3.lintegral_eq_tsum'']
    refine tsum_congr fun δ => ?_
    conv_lhs => rw [← show ν.map φ = ν from p2]
    rw [φ.measurableEmbedding.restrict_map, φ.measurableEmbedding.lintegral_map, φ.injective.preimage_image]
    refine lintegral_congr fun e => ?_
    change g (δ.1.1 * (r k * e.1 * (r k)⁻¹) * _) = _
    simp [mul_assoc]
  simp only [l1]
  refine Eq.trans ?_ (ENNReal.tsum_prod' (f := fun c => ∫⁻ e in E, g ((hr.equiv c).1 * (e.1 * y)) ∂ν))
  rw [hr.equiv.tsum_eq fun δ : Δ => ∫⁻ e in E, g (δ.1 * (e.1 * y)) ∂ν,
    ← lintegral_tsum fun δ : Δ => (cm δ.1).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h2] with e ⟨δ, d1, d2⟩
  refine ((tsum_eq_single δ fun δ' h => Set.indicator_of_notMem (fun h' => h (d2 δ' h')) f).trans ?_).symm
  exact (Set.indicator_of_mem d1 _).trans (hf _ δ.2 _)
theorem exists_quotientMeasure_subgroupOf [LocallyCompactSpace V] {ν E} (q : IsQ Γ V ν E) (hle : V ≤ U') {Δ : Subgroup U'}
    (hΔ : ∀ u : U', u.1 ∈ V → (u ∈ Δ ↔ u.1 ∈ Γ)) : ∃ ν' E', IsQ Δ (V.subgroupOf U') ν' E' ∧
      ∀ f : H → ℝ≥0∞, ∫⁻ e in E', f e.1.1 ∂ν' = ∫⁻ e in E, f e.1 ∂ν := by
  let φ : V ≃ₜ* V.subgroupOf U' :=
    { (Subgroup.subgroupOfEquivOfLe hle).symm with
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have := q.1
  obtain ⟨K, hK, hE⟩ := q.2.2.2
  refine ⟨ν.map φ.toHomeomorph, φ.toHomeomorph '' E, ⟨φ.isHaarMeasure_map ν,
    q.2.1.image_of_equiv φ.toHomeomorph.toEquiv ?_
    ⟨fun γ => ⟨φ.symm γ.1, (hΔ _ γ.1.2).1 γ.2⟩, fun γ => ⟨φ γ.1, (hΔ _ γ.1.2).2 γ.2⟩, fun γ => rfl, fun γ => rfl⟩
    (fun γ u => rfl), ?_, φ '' K, hK.image φ.continuous, Set.image_mono hE⟩, fun f => ?_⟩
  · exact (MeasurePreserving.symm φ.toHomeomorph.toMeasurableEquiv
      ⟨φ.toHomeomorph.measurable, rfl⟩).quasiMeasurePreserving
  · rw [φ.toHomeomorph.measurableEmbedding.map_apply, φ.toHomeomorph.injective.preimage_image, q.2.2.1]
  · rw [φ.toHomeomorph.measurableEmbedding.restrict_map, φ.toHomeomorph.measurableEmbedding.lintegral_map,
      φ.toHomeomorph.injective.preimage_image]; rfl
end abs
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {b c : Fin n}
  {Φ : GG F S0 n → ℂ} {χ : AddChar (AA F S0) ℂ}
def em (g : GG F S0 n) : Matrix (Fin n) (Fin n) (AA F S0) := of fun i j => en g i j
theorem em_mul (g h : GG F S0 n) : em (g * h) = em g * em h := Matrix.ext fun i j => by
  refine Prod.ext ?_ ?_ <;> simp [em, en, mul_apply, Prod.fst_sum, Prod.snd_sum]
def rv (x : Fin n → F) (g : GG F S0 n) : Fin n → AA F S0 := (fun i => toA F S0 (x i)) ᵥ* em g
theorem continuous_rowVector (x : Fin n → F) : Continuous (rv (S0 := S0) x) :=
  continuous_const.matrix_vecMul (continuous_matrix fun i j => continuous_adelicEntry i j)
theorem rowVector_mul (x : Fin n → F) (g h : GG F S0 n) : rv x (g * h) = rv x g ᵥ* em h := by rw [rv, em_mul, ← vecMul_vecMul, rv]
theorem rv_ratGL_mul (x : Fin n → F) (γ) (g : GG F S0 n) : rv x (rationalToAdelicGL₃ γ * g) = rv (x ᵥ* γ.val) g := by
  rw [rowVector_mul, rv, rv]; congr 1; funext j
  exact (RingHom.map_vecMul (toA F S0) γ.val x j).symm
variable [NeZero n]
def lastIndex₃ (n : ℕ) [NeZero n] : Fin n := ⟨n - 1, by have := NeZero.pos n; omega⟩
theorem rv_eA_eq_en_lst (g : GG F S0 n) (j) : rv (eA n F) g j = en g (lastIndex₃ n) j := by
  have := NeZero.pos n
  rw [rv, vecMul, dotProduct, Finset.sum_eq_single (lastIndex₃ n) (fun i _ hi => by
    rw [eA, if_neg fun e => hi (Fin.ext (by simp only [lastIndex₃]; omega)), map_zero, zero_mul]) (by simp), eA,
    if_pos (by simp only [lastIndex₃]; omega), map_one, one_mul]; rfl
theorem rv_eA_mul_of_inR {x : GG F S0 n} (h : InR (n - 1) x) (g) : rv (eA n F) (x * g) = rv (eA n F) g := by
  rw [rowVector_mul, ← one_mul g, rowVector_mul, one_mul]; congr 1; funext j
  have : j ≤ lastIndex₃ n := Fin.le_def.2 (by have := j.2; simp only [lastIndex₃]; omega)
  rw [rv_eA_eq_en_lst, rv_eA_eq_en_lst]
  exact Prod.ext ((h.1 _ j le_rfl this).trans ((one_mem (rowGrp n 0 _)) _ j (Nat.zero_le _) this).symm)
    ((h.2 _ j le_rfl this).trans ((one_mem (rowGrp n 0 _)) _ j (Nat.zero_le _) this).symm)
variable (F S0 n) in
def ΓR (k : ℕ) : Subgroup (NormOneAdelicGL F S0 n) := ((rowGrp n k F).map (rationalPointsGLHom S0)).subgroupOf _
theorem mem_ΓR {k} {g : NormOneAdelicGL F S0 n} : g ∈ ΓR n F S0 k ↔ ∃ γ ∈ rowGrp n k F, rationalToAdelicGL₃ γ = g.1 := Iff.rfl
theorem ΓR_le (k) : ΓR n F S0 k ≤ (ΓL F S0 _).subgroupOf (G1 F S0 _) := fun g ⟨γ, _, e⟩ => mem_ΓL.2 ⟨γ, e⟩
instance (k) : Countable (ΓR n F S0 k) := (Subgroup.inclusion_injective (ΓR_le k)).countable
def TruncatedWhittakerNormSq (χ : AddChar (AA F S0) ℂ) (Φ : GG F S0 n → ℂ) (S : Set (Fin n → AA F S0)) (k : ℕ) (g : GG F S0 n) : ℝ≥0∞ :=
  S.indicator 1 (rv (eA n F) g) * ‖PartialWhittakerFunction χ k Φ g‖ₑ ^ 2
theorem ind_meas {S : Set (Fin n → AA F S0)} (hS : IsClosed S) (x) :
    Measurable fun g : NormOneAdelicGL F S0 n => S.indicator (1 : (Fin n → AA F S0) → ℝ≥0∞) (rv x g.1) :=
  (measurable_const (a := (1 : ℝ≥0∞))).indicator
    (hS.preimage ((continuous_rowVector x).comp continuous_subtype_val)).measurableSet
theorem measurable_Gk (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) {S} (hS : IsClosed S) (k) : Measurable fun g : NormOneAdelicGL F S0 n => TruncatedWhittakerNormSq χ Φ S k g.1 :=
  (ind_meas hS _).mul (((W_cont h hΦ.1 k).comp continuous_subtype_val).measurable.enorm.pow_const 2)
theorem chain (h : IsNondegenerateAdeleCharacter₂ χ) (hΦ : Aut Φ) {S} (hS : IsClosed S) (l : GeneralLinearMeasureData F S0 (Fin n)) (d : ℕ) : ∀ k, k + 1 + d = n →
    ∃ D, IsFundamentalDomain (ΓR n F S0 k) D l.μ ∧ ∫⁻ g in D, TruncatedWhittakerNormSq χ Φ S (k + 1) g.1 ∂l.μ ≤
      ∫⁻ g in l.D, (∑' x : Fin n → F, S.indicator 1 (rv x g.1)) * ‖Φ g.1‖ₑ ^ 2 ∂l.μ := by
  have := l.haar
  induction d with
  | zero =>
    intro k hk
    obtain ⟨κ, η, hr⟩ := PoincareSeriesBound.exists_repsOf ((ΓL F S0 _).subgroupOf (G1 F S0 _)) (ΓR n F S0 k)
    have := hr.countable
    refine ⟨_, (fd_sub l.fd (ΓR_le k) hr).1, (lintegral_iUnion_le _ _).trans ?_⟩
    simp only [lint_smul (f := fun g : NormOneAdelicGL F S0 n => TruncatedWhittakerNormSq χ Φ S (k + 1) g.1)]
    rw [← lintegral_tsum (f := fun i (z : NormOneAdelicGL F S0 n) => TruncatedWhittakerNormSq χ Φ S (k + 1) (η i * z).1) fun i => ((measurable_Gk h hΦ hS _).comp (measurable_const_mul _)).aemeasurable]
    choose γ hγ using fun i => show ∃ γ, rationalToAdelicGL₃ γ = (η i).1 from mem_ΓL.1 (hr.1 i)
    refine lintegral_mono fun g => ?_
    obtain rfl : k = n - 1 := by omega
    simp only [Function.comp, TruncatedWhittakerNormSq, Subgroup.coe_mul, ← hγ, rv_ratGL_mul, show n - 1 + 1 = n from hk, W_top, hΦ.2]
    rw [ENNReal.tsum_mul_right]
    refine mul_le_mul_left (ENNReal.tsum_comp_le_tsum_of_injective (f := fun i => eA n F ᵥ* (γ i).val) (fun i j e => ?_)
      fun x => S.indicator 1 (rv x g.1)) _
    refine (hr.2 _ (hr.1 i)).unique (by simp) ⟨γ i * (γ j)⁻¹, lastBasis_vecMul_eq_iff.1 ?_, by simp [rationalGL_mul, rationalGL_inv, hγ]⟩
    rw [Units.val_mul, ← vecMul_vecMul, show eA n F ᵥ* (γ i).val = _ from e, vecMul_vecMul]; simp
  | succ d ih =>
    intro k hk
    obtain ⟨D, hD, hI⟩ := ih (k + 1) (by omega)
    let b : Fin n := ⟨k, by omega⟩
    let c : Fin n := ⟨k + 1, by omega⟩
    have hbc : (c : ℕ) = b + 1 := rfl
    have le : ΓR n F S0 k ≤ ΓR n F S0 (k + 1) := fun g ⟨γ, a, e⟩ => ⟨γ, row_le (Nat.le_succ _) a, e⟩
    obtain ⟨κ, η, hr⟩ := PoincareSeriesBound.exists_repsOf (ΓR n F S0 (k + 1)) (ΓR n F S0 k)
    have := hr.countable
    refine ⟨_, (fd_sub hD le hr).1, (lintegral_iUnion_le _ _).trans (le_trans ?_ hI)⟩
    simp only [lint_smul (f := fun g : NormOneAdelicGL F S0 n => TruncatedWhittakerNormSq χ Φ S (k + 1) g.1)]
    rw [← lintegral_tsum (f := fun i (z : NormOneAdelicGL F S0 n) => TruncatedWhittakerNormSq χ Φ S (k + 1) (η i * z).1) fun i => ((measurable_Gk h hΦ hS _).comp (measurable_const_mul _)).aemeasurable]
    choose γ h1 hγ using fun i => mem_ΓR.1 (hr.1 i)
    obtain ⟨ν', E', q', e'⟩ := exists_quotientMeasure_subgroupOf (qV (F := F) (S0 := S0) (n := n) c) (adelicRadicalGL_le_normOne _) (Δ := ΓR n F S0 (k + 1))
      fun u hu => ⟨fun a => ΓR_le _ a, fun a => let ⟨δ, e⟩ := mem_ΓL.1 a; ⟨δ, rat_N (e ▸ hu), e⟩⟩
    have iR : ∀ {x : GG F S0 n}, InR (k + 1) x → InR (n - 1) x := fun a =>
      ⟨row_le (by omega) a.1, row_le (by omega) a.2⟩
    rw [← lintegral_average_fundamentalDomain hD q' (fun δ ⟨γ, a, e⟩ u => ⟨fun m => by
        show (δ.1 * u.1 * δ.1⁻¹) ∈ ColumnUnipotentRadical n F S0 c
        rw [← show rationalToAdelicGL₃ γ = δ.1 from e]; exact (inR_rat a).conj m, fun m => by
        have := (inR_rat a).inv.conj (show δ.1 * u.1 * δ.1⁻¹ ∈ ColumnUnipotentRadical n F S0 c from m)
        rw [show rationalToAdelicGL₃ γ = δ.1 from e] at this
        simpa [mul_assoc, Subgroup.mem_subgroupOf] using this⟩) (measurable_Gk h hΦ hS _) fun δ ⟨γ, a, e⟩ z => by
      rw [Subgroup.coe_mul, ← show rationalToAdelicGL₃ γ = δ.1 from e, TruncatedWhittakerNormSq, TruncatedWhittakerNormSq, rv_eA_mul_of_inR (iR (inR_rat a)), W_row (b := c) h hΦ a]]
    refine lintegral_mono fun g => ?_
    simp only [Function.comp, Subgroup.coe_mul, ← hγ]
    rw [e' fun u => TruncatedWhittakerNormSq χ Φ S (k + 1 + 1) (u * g.1)]
    simp only [TruncatedWhittakerNormSq, fun i => rv_eA_mul_of_inR (iR (inR_rat (h1 i))) g.1, fun u : ColumnUnipotentRadical n F S0 c => rv_eA_mul_of_inR (inR_V u.2) g.1]
    rw [ENNReal.tsum_mul_left, lintegral_const_mul' _ _ (by by_cases e : rv (eA n F) g.1 ∈ S <;> simp [e])]
    refine mul_le_mul_right ?_ _
    have cc := (periodic_partialWhittakerFunction_column h hΦ hbc g.1).1
    have inj : Function.Injective fun i => row b c (γ i) := fun i j e =>
      (hr.2 _ (hr.1 i)).unique (by simp) ⟨γ i * (γ j)⁻¹, (row_eq hbc (h1 i) (h1 j)).1 e, by
        simp [rationalGL_mul, rationalGL_inv, hγ]⟩
    have e2 : ∫⁻ u in UnipotentColumnFundamentalDomain n F S0 c, ‖PartialWhittakerFunction χ (k + 1 + 1) Φ (u.1 * g.1)‖ₑ ^ 2 ∂νV n F S0 c =
        ENNReal.ofReal (∫ u in UnipotentColumnFundamentalDomain n F S0 c, ‖hh χ Φ b c g.1 (pc c u.1)‖ ^ 2 ∂νV n F S0 c) := by
      rw [ofReal_integral_eq_lintegral_ofReal ((qV c).integrableOn
        (f := fun u => ‖hh χ Φ b c g.1 (pc c u.1)‖ ^ 2) ((cc.comp (isRationalAdditiveSurjection_columnProjection hbc).cont).norm.pow 2))
        (.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr fun u => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_norm, show PartialWhittakerFunction χ (k + 1 + 1) Φ (u.1 * g.1) = _ from
        fac h hΦ hbc u.2 g.1, norm_mul, ψ', norm_mul, h.nrm, h.norm_ch₂, one_mul, one_mul]
    rw [e2]
    refine ENNReal.summable.tsum_le_of_sum_le fun s => ?_
    classical
    have := bessel' h (qV c) (isRationalAdditiveSurjection_columnProjection hbc) cc (s.image fun i => row b c (γ i))
    rw [Finset.sum_image inj.injOn] at this
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal this)
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact congrArg (‖·‖ₑ ^ 2) (fourierCoeff_row_eq_partialWhittakerFunction h hΦ hbc (h1 i) g.1).symm
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.PoissonWeilSplitting
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Red LocalHarmonicAnalysis.Four WhittakerFunctionals SymplecticTransfer.AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
abbrev X (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) := Fin n → AA F S0
instance (priority := high) : MeasurableSpace (X F S0 n) := borel _
instance : BorelSpace (X F S0 n) := ⟨rfl⟩
abbrev Y (n : ℕ) (T : Finset (Pf F S0)) :=
  (InfinitePlace F → Fin n → ℝ) × (∀ v : S0, Fin n → Fv F v.1) × ∀ v : T, Fin n → Fv F v.1.1
instance bY1 : BorelSpace (InfinitePlace F → Fin n → ℝ) := Pi.borelSpace
instance bY2 : BorelSpace (∀ v : S0, Fin n → Fv F v.1) := Pi.borelSpace
instance bY3 (T : Finset (Pf F S0)) : BorelSpace (∀ v : T, Fin n → Fv F v.1.1) := Pi.borelSpace
instance bY4 (T : Finset (Pf F S0)) : BorelSpace ((∀ v : S0, Fin n → Fv F v.1) × ∀ v : T, Fin n → Fv F v.1.1) :=
  Prod.borelSpace
instance bY (T : Finset (Pf F S0)) : BorelSpace (Y n T) := Prod.borelSpace
def productVectorMeasure (n : ℕ) (T : Finset (Pf F S0)) : Measure (Y n T) :=
  (Measure.pi fun _ => volume).prod ((Measure.pi fun v => integralVectorHaar n v.1).prod (Measure.pi fun v => integralVectorHaar n v.1.1))
instance (T : Finset (Pf F S0)) : (productVectorMeasure n T).IsAddHaarMeasure := by
  have : (Measure.pi fun _ : InfinitePlace F => (volume : Measure (Fin n → ℝ))).IsAddHaarMeasure :=
    Measure.pi.isAddHaarMeasure _
  have : (Measure.pi fun v : S0 => integralVectorHaar n v.1).IsAddHaarMeasure := inferInstance
  have : (Measure.pi fun v : T => integralVectorHaar n v.1.1).IsAddHaarMeasure := inferInstance
  have : ((Measure.pi fun v : S0 => integralVectorHaar n v.1).prod (Measure.pi fun v : T => integralVectorHaar n v.1.1)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact Measure.prod.instIsAddHaarMeasure _ _
abbrev SR (F : Type) [Field F] [NumberField F] (S0 : Finset (Pl F)) (n : ℕ) :=
  (InfinitePlace F → SchwartzMap (Fin n → ℝ) ℂ) × ∀ v : S0, SchwartzBruhatSpace n v.1
variable (ΦR : SR F S0 n) (Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1)
variable {Φ} {T : Finset (Pf F S0)} (hT : ∀ v ∉ T, (Φ v).1 = integralVectorIndicator n v.1)
include hT
end LocalHarmonicAnalysis.PoissonWeilSplitting
end
end
