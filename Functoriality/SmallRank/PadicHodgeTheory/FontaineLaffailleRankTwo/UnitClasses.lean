import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.FlatRepresentations
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.HilbertNinety
import Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LangTheoremOverTilt
import Mathlib.RingTheory.DualNumber
section
open PadicHodge IsLocalRing AutomorphyLiftingStatement Module
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.t
open TotallyRealModularity.FontaineLaffaille.h
variable {p : ℕ} [hp : Fact p.Prime]
theorem norm_zz_eq_one (a : ZMod p) : ‖(rootOfUnityPow a : Qp p)‖ = 1 := norm_eq_one_of_pow_eq_one_padic hp.out.ne_zero (rootOfUnityPow_pow_eq_one a)
theorem isUnitKummerClass_iff_exists_norm_eq_one {c : PadicHodge.Γ p → ZMod p} : IsUnitKummerClass p c ↔ ∃ y, ‖y‖ = 1 ∧ IsInertialKummerGenerator c y := by
  refine ⟨fun ⟨ζ, y, a, b, e⟩ => ?_, fun ⟨y, a, b⟩ => ⟨_, y, (prim (p := p) hp.out.ne_zero).choose_spec, a, b⟩⟩
  obtain ⟨i, rfl⟩ := exists_rootOfUnityPow_eq_of_pow_eq_one a.pow_eq_one
  have i0 : i ≠ 0 := by
    rintro rfl
    exact a.ne_one hp.out.one_lt (AddChar.map_zero_eq_one _)
  refine ⟨y ^ i⁻¹.val, by rw [norm_pow, b, one_pow], fun g d => ?_⟩
  rw [map_pow, e g d, mul_pow, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, nsmul_eq_mul,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm (c g), inv_mul_cancel_left₀ i0]
section
variable {A : Type} [CommRing A] [Algebra (ZMod p) A] {χ C : PadicHodge.Γ p → A}
  (hχ : ∀ g, Deg g 0 0 → χ g = 1) (hC : ∀ g h, C (g * h) = C g + algebraMap (ZMod p) A (ce g) * χ g * C h)
include hχ hC
theorem cj (t : Dual (ZMod p) A) (f g : PadicHodge.Γ p) (d : Deg g 0 0) :
    ce f * t (χ f * C (f⁻¹ * g * f)) = t (C g) + (ce g - 1) * t (C f) := by
  have a := hC f (f⁻¹ * g * f)
  rw [show f * (f⁻¹ * g * f) = g * f by group, hC, hχ g d] at a
  rw [← smul_eq_mul, ← smul_eq_mul (ce g - 1), ← map_smul, ← map_smul, ← map_add, Algebra.smul_def, Algebra.smul_def]
  refine congrArg t ?_
  simp only [map_sub, map_one]
  linear_combination -a
theorem unit (U : Subgroup (PadicHodge.Γ p)) (hU : IsOpen (U : Set (PadicHodge.Γ p))) (h0 : ∀ g ∈ U, C g = 0) (t : Dual (ZMod p) A)
    (f : PadicHodge.Γ p) : IsUnitKummerClass p fun g => t ((1 - χ f) * C g) := by
  obtain ⟨y, y0, hy⟩ := h90 (Z.InertiaSubgroup₂ p) U hU (fun g => rootOfUnityPow (t (χ f * C g))) (fun _ => rootOfUnityPow_ne_zero _)
    (fun g a h _ => by
      rw [hC, hχ g a, galois_zz_eq_zz_ce_mul, ← AddChar.map_add_eq_mul, mul_add, map_add, mul_one, mul_left_comm, ← Algebra.smul_def,
        map_smul, smul_eq_mul]) fun g a => by rw [h0 g a, mul_zero, map_zero, AddChar.map_zero_eq_one]
  have a : IsInertialKummerGenerator (fun g => t (χ f * C g)) y := hy
  have b := (a.conj (c' := fun g => t (C g)) f _ (cj hχ hC t f)).div a
  refine isUnitKummerClass_iff_exists_norm_eq_one.2 ⟨_, ?_, fun g d => (b g d).trans ?_⟩
  · rw [norm_div, norm_mul, norm_gal, norm_zz_eq_one, mul_one, div_self (norm_ne_zero_iff.2 y0)]
  · simp only [Pi.sub_apply, ← map_sub, sub_mul, one_mul]
end
theorem lam {k : Type} [Field k] [Algebra (ZMod p) k] {χ : PadicHodge.Γ p →* kˣ} {C : PadicHodge.Γ p → k} (hχ : ∀ g, Deg g 0 0 → χ g = 1)
    (hC : ∀ g h, C (g * h) = C g + algebraMap (ZMod p) k (ce g) * χ g * C h) (hu : IsUnitKummerClassOver p C) :
    ∃ Λ : Dual (ZMod p) k →+ kl p, (∀ t : Dual (ZMod p) k, IsKummerResidue (fun g => t (C g)) (Λ t)) ∧
      ∀ g t, gk g (Λ (tw t (χ g))) = Λ t := by
  choose Λ hΛ using fun t : Dual (ZMod p) k => let ⟨_, a, b⟩ := isUnitKummerClass_iff_exists_norm_eq_one.1 (hu t); b.ex a
  refine ⟨AddMonoidHom.mk' Λ fun a b => (hΛ (a + b)).uniq ((hΛ a).add (hΛ b)), hΛ, fun g t => ?_⟩
  obtain ⟨y, x, a, b, e⟩ := hΛ (tw t (χ g))
  refine IsKummerResidue.uniq ⟨_, gO g x, a.conj g _ (h.cj hχ hC t g), ?_, congrArg (gk g) e⟩ (hΛ t)
  rw [mul_pow, rootOfUnityPow_pow_eq_one, mul_one, ← map_pow, b, map_add, map_one, map_mul, map_natCast]; rfl
theorem h1u : H1u p := by
  intro k _ _ _ _ χ c₁ c₂ U h2 hU h0 hχ k₁ k₂
  let _ := ZMod.algebra (kl p) p
  have e : ∀ g, cy p k g = algebraMap (ZMod p) k (ce g) := fun g => alg_eq _
  simp only [e] at k₁ k₂ ⊢
  refine ⟨fun h1 t => ?_, fun a b h u t => ?_, fun u₁ u₂ => ?_⟩
  · obtain ⟨f, hf⟩ : ∃ f, χ f ≠ 1 := not_forall.1 fun h => h1 (MonoidHom.ext h)
    have f1 : 1 - (χ f : k) ≠ 0 := fun e => hf (Units.ext (sub_eq_zero.1 e).symm)
    simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, inv_mul_cancel_left₀ f1] using
      unit (χ := fun g => (χ g : k)) (fun g d => by rw [hχ g d]; rfl) k₁ U hU (fun g a => (h0 g a).2.1) (tw t (1 - χ f : k)⁻¹) f
  · obtain ⟨y, n, s⟩ := isUnitKummerClass_iff_exists_norm_eq_one.1 (u (tw t a))
    refine isUnitKummerClass_iff_exists_norm_eq_one.2 ⟨y * rootOfUnityPow (t b), by rw [norm_mul, n, norm_zz_eq_one, one_mul], fun g d => ?_⟩
    beta_reduce
    rw [map_mul, s g d, galois_zz_eq_zz_ce_mul, h g d, map_add, ← map_one (algebraMap (ZMod p) k), ← map_sub, ← Algebra.smul_def,
      map_smul, smul_eq_mul, AddChar.map_add_eq_mul, show ce g * t b = (ce g - 1) * t b + t b by ring,
      AddChar.map_add_eq_mul]
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]; ring
  · obtain ⟨Λ₁, s₁, t₁⟩ := lam hχ k₁ u₁
    obtain ⟨Λ₂, s₂, t₂⟩ := lam hχ k₂ u₂
    obtain ⟨a₁, a₂, n, z⟩ := eig gk exists_natCast_eq_of_gk_fixed (fun g => (χ g : k)) Λ₁ Λ₂ t₁ t₂
    obtain ⟨b, hb⟩ := cob (C := fun g => a₁ * c₁ g + a₂ * c₂ g) hχ (fun g h => by rw [k₁, k₂]; ring) h2 fun t => by
      have := (s₁ (tw t a₁)).add (s₂ (tw t a₂))
      rw [z] at this
      simp only [map_add]; exact this
    exact ⟨a₁, a₂, b, n, hb⟩
end TotallyRealModularity.FontaineLaffaille.t
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.t
variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A] {n n' h : ℕ}
theorem matrix_fin_one_mul_apply₄ {B : Type} [CommRing B] (X Z : Matrix (Fin 1) (Fin 1) B) : (X * Z) 0 0 = X 0 0 * Z 0 0 := by
  simp [Matrix.mul_apply]
theorem ext1 {B : Type} {X Z : Matrix (Fin 1) (Fin 1) B} (e : X 0 0 = Z 0 0) : X = Z := by
  ext i j; fin_cases i; fin_cases j; exact e
theorem cj1 (X Z : GL (Fin 1) A) : (X * Z * X⁻¹).val 0 0 = Z.val 0 0 := by
  have e : (X * X⁻¹).val 0 0 = 1 := by rw [mul_inv_cancel]; simp
  simp only [Units.val_mul, matrix_fin_one_mul_apply₄] at e ⊢
  linear_combination (Z.val 0 0) * e
def sc (x : Aˣ) : GL (Fin 1) A := GeneralLinearGroup.scalar (Fin 1) x
theorem sc_val (x : Aˣ) : (sc x).val 0 0 = x := by simp [sc]
theorem periodMatrix_rank_one (X : GL (Fin 1) A) (m : ℕ) : WachFrobeniusMatrix (p := p) X (fun _ => m) 0 0 = aR p A (X.val 0 0) * iR p A (qt p) ^ m := by
  rw [WachFrobeniusMatrix, matrix_fin_one_mul_apply₄]; simp
theorem mono {X : GL (Fin n) A} {μ ρ Y} (H : IsFontaineLaffaille (p := p) 0 X μ ρ Y) : IsFontaineLaffaille 1 X μ ρ Y :=
  ⟨fun j => (H.le j).trans zero_le_one, H.phi,
    let ⟨Q, e⟩ := H.inv; ⟨iR p A (mu p) • Q, by rw [Matrix.mul_smul, e, pow_zero, one_smul, pow_one]⟩, H.gal⟩
theorem isFontaineLaffaille_det {X : GL (Fin n) A} {μ ρ Y} (H : IsFontaineLaffaille (p := p) h X μ ρ Y) :
    IsFontaineLaffaille (p := p) (n * h) (sc (GeneralLinearGroup.det X)) (fun _ => ∑ i, μ i)
      (fun g => sc (GeneralLinearGroup.det (ρ g))) (Matrix.of fun _ _ => Y.det) := by
  obtain ⟨Y', hY'⟩ := H.inv
  have m : ∀ {B C : Type} [CommRing B] [CommRing C] (f : B →+* C) (Z : Matrix (Fin n) (Fin n) B),
      (Z.map f).det = f Z.det := fun f Z => by rw [RingHom.map_det, RingHom.mapMatrix_apply]
  refine ⟨fun _ => ?_, ext1 ?_, ⟨Matrix.of fun _ _ => Y'.det, ext1 ?_⟩, fun g => ?_⟩
  · simpa using Finset.sum_le_card_nsmul Finset.univ μ h fun i _ => H.le i
  · have e := congrArg Matrix.det H.phi
    rw [m, WachFrobeniusMatrix, det_mul, det_mul, det_diagonal, Finset.prod_pow_eq_pow_sum, m] at e
    rw [matrix_fin_one_mul_apply₄, periodMatrix_rank_one, sc_val]; exact e
  · have e := congrArg Matrix.det hY'
    rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul] at e
    simp [matrix_fin_one_mul_apply₄, e, mul_comm h n]
  · obtain ⟨W, hW⟩ := H.gal g
    obtain ⟨w, hw⟩ := Fr.det_one_add (iR p A (mu p) ^ (p - 1)) W
    have e := congrArg Matrix.det hW
    rw [det_mul, det_mul, m, m, hw] at e
    refine ⟨Matrix.of fun _ _ => w, ext1 ?_⟩
    simpa [matrix_fin_one_mul_apply₄, sc_val] using e
theorem mor_red {A' : Type} [CommRing A'] [Algebra ℤ_[p] A'] (f : A →ₐ[ℤ_[p]] A') {c U : Matrix (Fin n) (Fin n') A}
    {W : Matrix (Fin n) (Fin n') (AinfWithCoefficients p A)} {Y : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)} {Y' : Matrix (Fin n') (Fin n') (AinfWithCoefficients p A)}
    (e : c.map (aR p A) * Y' = Y * (U.map (aR p A) + iR p A (mu p) ^ (p - 1) • W)) :
    (c.map f).map (aR p A') * Y'.map (mx f).R =
      Y.map (mx f).R * ((U.map f).map (aR p A') + iR p A' (mu p) ^ (p - 1) • W.map (mx f).R) := by
  have a1 : ∀ c : Matrix (Fin n) (Fin n') A, (c.map (aR p A)).map (mx f).R = (c.map f).map (aR p A') :=
    fun c => Matrix.ext fun _ _ => Mor.morphism_map_coeff _ _
  have a2 : ∀ b, (mx f).R (iR p A b) = iR p A' b := fun b => Mor.morphism_map_ainf _ _
  simpa only [Matrix.map_mul, a1, Matrix.map_add _ (map_add _), smul_matrix_map, map_pow, a2] using congrArg (·.map (mx f).R) e
variable [fin : Module.Finite ℤ_[p] A] (h0 : (p : A) = 0)
include h0
omit fin in
theorem pi_mu_pow_pred_eq_zero : Fr.PiR p A (iR p A (mu p)) ^ (p - 1) = 0 := by
  rw [Fr.Pi_mu h0, zero_pow (by have := hp.out.two_le; omega)]
theorem a0 {x : A} (e : aR p A x = 0) : x = 0 := (FB.pk fin h0).am x (by rw [e]; exact dvd_zero _)
omit h0 fin in
theorem fontaineLaffaille_rankOne_period {X : GL (Fin 1) A} {μ ρ Y} (H : IsFontaineLaffaille (p := p) 0 X μ ρ Y) : IsUnit (Fr.PiR p A (Y 0 0)) := by
  obtain ⟨Q, e⟩ := H.inv
  have := congrFun (congrFun e 0) 0
  rw [matrix_fin_one_mul_apply₄, pow_zero, one_smul, one_apply_eq] at this
  exact (IsUnit.of_mul_eq_one _ this).map _
theorem unr0 {X : GL (Fin 1) A} {μ ρ Y} (H : IsFontaineLaffaille (p := p) 0 X μ ρ Y) {g : PadicHodge.Γ p} (d : Deg g 0 0) :
    (ρ g).val 0 0 = 1 := by
  obtain ⟨W, e⟩ := H.gal g
  have := congrArg (Fr.PiR p A) (congrFun (congrFun e 0) 0)
  simp only [matrix_fin_one_mul_apply₄, map_apply, Matrix.add_apply, one_apply_eq,
    Matrix.smul_apply, smul_eq_mul, map_mul, map_add, map_one, map_pow,
    pi_mu_pow_pred_eq_zero h0, Fr.pi_apply_coeff_inclusion, Fr.Pi_g h0 d, zero_mul, add_zero, mul_one] at this
  refine sub_eq_zero.1 (a0 h0 ((fontaineLaffaille_rankOne_period H).mul_left_eq_zero.1 ?_))
  rw [map_sub, map_one, sub_mul, this, one_mul, sub_self]
theorem rig [IsLocalRing A] (h7 : 7 ≤ p) {X X' : GL (Fin 1) A} {ρ Y Y'} (H : IsFontaineLaffaille (p := p) 0 X (fun _ => 0) ρ Y)
    (H' : IsFontaineLaffaille (p := p) 0 X' (fun _ => 0) ρ Y') : X.val 0 0 = X'.val 0 0 := by
  obtain ⟨U, W, -, r, e⟩ := fontaineLaffailleFullyFaithful_holds p 1 1 0 A X X' _ _ ρ ρ Y Y' 1 ⟨fin, inferInstance⟩ h0 (by omega) H H' fun g => by simp
  have := congrArg (Fr.PiR p A) (congrFun (congrFun e 0) 0)
  simp only [matrix_fin_one_mul_apply₄, map_apply, Matrix.add_apply, one_apply_eq,
    Matrix.smul_apply, smul_eq_mul, map_mul, map_add, map_one, map_pow,
    pi_mu_pow_pred_eq_zero h0, Fr.pi_apply_coeff_inclusion, zero_mul, add_zero, one_mul] at this
  have u : IsUnit (aR p A (U 0 0)) := isUnit_of_mul_isUnit_right (this ▸ fontaineLaffaille_rankOne_period H')
  have r' := congrFun (congrFun r 0) 0
  simp only [matrix_fin_one_mul_apply₄, weightScaledMatrix, of_apply, Nat.sub_self, pow_zero, one_mul] at r'
  refine sub_eq_zero.1 (a0 h0 (u.mul_left_eq_zero.1 ?_))
  rw [← map_mul, sub_mul, ← r', mul_comm, sub_self, map_zero]
theorem nz {X : GL (Fin n) A} {μ ρ Y} (F : IsFontaineLaffaille (p := p) h X μ ρ Y) {U : Matrix (Fin n) (Fin n') A}
    {W : Matrix (Fin n) (Fin n') (AinfWithCoefficients p A)} (e : Y * (U.map (aR p A) + iR p A (mu p) ^ (p - 1) • W) = 0) (i j) :
    U i j = 0 := by
  have K := FB.pk fin h0
  obtain ⟨Q, hQ⟩ := F.inv
  have e5 := BreuilKisin.GaloisInvariantsOfPeriods.left_cancel (pow_mem K.nzd h) hQ (e.trans (Matrix.mul_zero Y).symm)
  have e7 : aR p A (U i j) + iR p A (mu p) ^ (p - 1) * W i j = 0 := congrFun (congrFun e5 i) j
  refine K.am _ ?_
  rw [eq_neg_of_add_eq_zero_left e7]
  exact dvd_neg.2 ((dvd_pow_self _ (by have := hp.out.two_le; omega)).mul_right _)
omit h0 in
theorem tri [IsLocalRing A] {k : Type} [Field k] [Finite k] [Algebra ℤ_[p] k] (f : A →ₐ[ℤ_[p]] k)
    (hf : ∀ a, f a ≠ 0 → IsUnit a) (h3 : 3 ≤ p) {X : GL (Fin 2) A} {ρ Y} (F : IsFontaineLaffaille (p := p) 1 X ![0, 1] ρ Y)
    {X₁ : GL (Fin 1) A} {α Y₁} (F₁ : IsFontaineLaffaille (p := p) 1 X₁ (fun _ => 0) α Y₁) (e₀ : X₁.val 0 0 = X.val 0 0) {u : A}
    (e₁ : u * X.val 0 0 = X.val 1 0) (p0 : (p : A) = 0) :
    ∃ T : GL (Fin 2) A, ∀ g, (T * ρ g * T⁻¹).val 1 0 = 0 ∧ (T * ρ g * T⁻¹).val 0 0 = (α g).val 0 0 := by
  obtain ⟨c, W, e, i⟩ := fLmor p 2 1 1 A X X₁ ![0, 1] (fun _ => 0) ρ α Y Y₁ !![1; u] ⟨fin, inferInstance⟩ h3 F F₁
    (fun i j h => absurd h (Nat.not_lt_zero _)) (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [weightScaledMatrix, Matrix.mul_apply, Fin.sum_univ_two, e₀, e₁, p0])
  obtain ⟨v₁, v₂, hv⟩ : ∃ v₁ v₂, c 0 0 * v₂ - v₁ * c 1 0 = 1 := by
    by_cases a : f (c 0 0) = 0
    · by_cases b : f (c 1 0) = 0
      · have e2 := mor_red f e
        rw [show (c.map f).map (aR p k) = 0 from Matrix.ext fun i j => by
          fin_cases i <;> fin_cases j <;> simp [a, b], Matrix.zero_mul] at e2
        simpa using nz (fin := Module.Finite.of_finite) FB.p_zero (AinfFrobeniusEquations.IsFontaineLaffaille.map f F) e2.symm 0 0
      · obtain ⟨w, hw⟩ := (hf _ b).exists_left_inv
        exact ⟨-w, 0, by rw [← hw]; ring⟩
    · obtain ⟨w, hw⟩ := (hf _ a).exists_left_inv
      exact ⟨0, w, by rw [← hw]; ring⟩
  let T : GL (Fin 2) A := GeneralLinearGroup.mk'' !![c 0 0, v₁; c 1 0, v₂] (by rw [det_fin_two_of, hv]; exact isUnit_one)
  have hT : T.val * !![(1 : A); 0] = c := by
    rw [show T.val = !![c 0 0, v₁; c 1 0, v₂] from rfl]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨T⁻¹, fun g => ?_⟩
  have m : (T⁻¹ * ρ g * T⁻¹⁻¹).val * !![(1 : A); 0] = !![(1 : A); 0] * (α g).val := by
    rw [inv_inv, Units.val_mul, Units.val_mul, Matrix.mul_assoc, hT, Matrix.mul_assoc, i, ← Matrix.mul_assoc, ← hT,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  generalize (T⁻¹ * ρ g * T⁻¹⁻¹).val = M at m ⊢
  exact ⟨by simpa [Matrix.mul_apply] using congrFun (congrFun m 1) 0,
    by simpa [Matrix.mul_apply] using congrFun (congrFun m 0) 0⟩
end TotallyRealModularity.FontaineLaffaille.t
end
end
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations TrivSqZeroExt
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.t
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k]
def DualNumberDiagonal : GL (Fin 2) (DualNumber k) := GeneralLinearGroup.mk''
  !![1 + DualNumber.eps, 0; 0, 1 - DualNumber.eps] (by
  rw [det_fin_two_of, isUnit_iff_isUnit_fst]; simp)
theorem ex_e {d : DualNumber k} (h : d ≠ 0) : ∃ e, e * d = DualNumber.eps := by
  by_cases a : d.fst = 0
  · have b : d.snd ≠ 0 := fun b => h (TrivSqZeroExt.ext a b)
    exact ⟨inl d.snd⁻¹, by ext <;> simp [a, b]⟩
  · exact ⟨inr d.fst⁻¹, by ext <;> simp [a]⟩
variable [Finite k] [Algebra ℤ_[p] k]
abbrev fD (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k] : DualNumber k →ₐ[ℤ_[p]] k := fstHom _ _ _
abbrev iD (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k] : k →ₐ[ℤ_[p]] DualNumber k := inlAlgHom _ _ _
theorem exists_triangular_deformation_const_det (h11 : 11 ≤ p) {X : GL (Fin 2) k} {ρ Y} (F : IsFontaineLaffaille (p := p) 1 X ![0, 1] ρ Y) (x0 : X.val 0 0 ≠ 0) :
    ∃ (c : GL (Fin 2) k) (r : PadicHodge.Γ p → GL (Fin 2) (DualNumber k)) (U : Subgroup (PadicHodge.Γ p)), IsOpen (U : Set (PadicHodge.Γ p)) ∧
      (∀ g ∈ U, (r g).val 0 1 = 0) ∧ (∀ g h, r (g * h) = r g * r h) ∧
      (∀ g i j, (c * ρ g * c⁻¹).val i j = ((r g).val i j).fst) ∧ (∀ g, (r g).val 1 0 = 0) ∧
      (∀ g, Deg g 0 0 → (r g).val 0 0 = 1) ∧ (∀ g, (r g).val 0 0 * (r g).val 1 1 = inl (ρ g).val.det) ∧
      ∃ g, ((r g).val 0 0).snd ≠ 0 := by
  have : Finite (DualNumber k) := inferInstanceAs (Finite (k × k))
  have fin : Module.Finite ℤ_[p] (DualNumber k) := Module.Finite.of_finite
  have hA : IsFiniteLocalPadicAlgebra p (DualNumber k) := ⟨fin, inferInstance⟩
  have p0 : (p : DualNumber k) = 0 := by rw [← map_natCast (iD p k), FB.p_zero, map_zero]
  have hf : ∀ a, fD p k a ≠ 0 → IsUnit a := fun a h => isUnit_iff_isUnit_fst.2 (Ne.isUnit h)
  obtain ⟨X', hX'⟩ : ∃ X', X' = GeneralLinearGroup.map (iD p k).toRingHom X * DualNumberDiagonal := ⟨_, rfl⟩
  have hv : X'.val = X.val.map (iD p k) * !![(1 : DualNumber k) + DualNumber.eps, 0; 0, 1 - DualNumber.eps] := by rw [hX']; rfl
  have hX : GeneralLinearGroup.map (fD p k).toRingHom X' = X := Units.ext (Matrix.ext fun i j => by
    change (X'.val i j).fst = _
    fin_cases j <;> simp [hv, Matrix.mul_apply])
  have h00 : X'.val 0 0 = inl (X.val 0 0) * (1 + DualNumber.eps) := by simp [hv, Matrix.mul_apply]
  obtain ⟨ρ', Y', F', hρ, -⟩ := ((fLex p 2 1 _ X' ![0, 1] hA (by omega) F.le).2.2 k (fD p k)).2
    (fun a => ⟨inl a, rfl⟩) inferInstance ρ Y (hX.symm ▸ F)
  obtain ⟨x, hx⟩ := hf (X'.val 0 0) (by simpa [h00] using x0)
  obtain ⟨α, Y₁, F₁⟩ := (fLex p 1 0 _ (sc x) (fun _ => 0) hA (by omega) fun _ => le_rfl).1
  obtain ⟨T, hT⟩ := tri (fD p k) hf (by omega) F' (mono F₁) ((sc_val x).trans hx) (u := X'.val 1 0 * x⁻¹)
    (by rw [← hx, Units.inv_mul_cancel_right]) p0
  obtain ⟨hom, cts, -⟩ := (fLex p 2 1 _ X' ![0, 1] hA (by omega) F.le).2.1 _ _ F'
  obtain ⟨U, hU, hu⟩ := cts 1
  have G := AinfFrobeniusEquations.IsFontaineLaffaille.map (iD p k) (isFontaineLaffaille_det F)
  rw [show GeneralLinearGroup.map (iD p k).toRingHom (sc (GeneralLinearGroup.det X)) = sc (GeneralLinearGroup.det X') from
    Units.ext (ext1 (by
      change inl ((sc _).val 0 0) = _
      rw [sc_val, sc_val, GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply, hv, det_mul, det_fin_two_of,
        det_fin_two, det_fin_two]
      ext <;> simp))] at G
  obtain ⟨z, -, hz⟩ := ((fLex p 1 (2 * 1) _ _ _ hA (by omega) G.le).2.1 _ _ G).2.2 _ _ (isFontaineLaffaille_det F')
  refine ⟨GeneralLinearGroup.map (fD p k).toRingHom T, fun g => T * ρ' g * T⁻¹, U, hU, fun g a => ?_, fun g h => ?_,
    fun g i j => ?_, fun g => (hT g).1, fun g d => (hT g).2.trans (unr0 p0 F₁ d), fun g => ?_, ?_⟩
  · have : ρ' g = 1 := Units.ext (sub_eq_zero.1 (Matrix.ext fun i j => by simpa [p0] using hu g a trivial i j))
    simp [this]
  · simp only [hom g trivial h trivial]; group
  · rw [← hρ, ← map_inv, ← map_mul, ← map_mul]; rfl
  · have e := congrArg (fun M : GL (Fin 1) (DualNumber k) => M.val 0 0) (hz g)
    simp only [cj1, sc_val] at e
    have e2 : (T * ρ' g * T⁻¹).val.det = (ρ' g).val.det := det_units_conj T _
    rw [det_fin_two, (hT g).1, mul_zero, sub_zero] at e2
    refine e2.trans (e.trans ?_)
    change inl ((sc _).val 0 0) = _
    rw [sc_val]; rfl
  · by_contra! hn
    have G₁ := AinfFrobeniusEquations.IsFontaineLaffaille.map (iD p k) (AinfFrobeniusEquations.IsFontaineLaffaille.map (fD p k) F₁)
    rw [show BreuilKisin.psh (iD p k).toRingHom (BreuilKisin.psh (fD p k).toRingHom α) = α from funext fun g => Units.ext (ext1
      (TrivSqZeroExt.ext rfl (((congrArg snd (hT g).2).symm.trans (hn g)).symm)))] at G₁
    have e : (sc x).val 0 0 = inl ((sc x).val 0 0).fst := rig p0 (by omega) F₁ G₁
    rw [sc_val, hx, h00] at e
    exact x0 (by simpa using congrArg snd e)
theorem tri' : TriangularUnitClassStatement p := by
  intro k _ _ _ _ X ρ Y h11 F x0
  obtain ⟨c, r, U, hU, h0, hom, hc, h10, h00, hd, g₁, hg₁⟩ := exists_triangular_deformation_const_det h11 F x0
  have ec : ∀ g, algebraMap (ZMod p) (DualNumber k) (h.ce g) = inl (cy p k g) := fun g =>
    congrArg inl (h.alg_eq (k := k) _).symm
  have c0 : ∀ g, cy p k g ≠ 0 := fun g => ((Units.isUnit _).map (algebraMap ℤ_[p] k)).ne_zero
  have ci : ∀ g, (inl (cy p k g) * inl (cy p k g)⁻¹ : DualNumber k) = 1 := fun g => by
    rw [inl_mul_inl, mul_inv_cancel₀ (c0 g), inl_one]
  have dc : ∀ g, Deg g 0 0 → (r g).val 1 1 * inl (cy p k g) = 1 := fun g d => by
    have G := isFontaineLaffaille_det F
    obtain ⟨Q, e⟩ := G.inv
    obtain ⟨W, e'⟩ := G.gal g
    have := Fr.rk1 (x := X.val.det) (m := 1) (H := 2 * 1) (χ := (ρ g).val.det) (y := Y.det) (y' := Q 0 0) (w := W 0 0)
      (GeneralLinearGroup.det X).ne_zero (by simpa [matrix_fin_one_mul_apply₄, periodMatrix_rank_one, sc_val] using congrFun (congrFun G.phi 0) 0)
      (by simpa [matrix_fin_one_mul_apply₄] using congrFun (congrFun e 0) 0) d (by simpa [matrix_fin_one_mul_apply₄, sc_val] using congrFun (congrFun e' 0) 0)
    rw [show (r g).val 1 1 = inl (ρ g).val.det by rw [← hd, h00 g d, one_mul], inl_mul_inl, ← inl_one]
    exact congrArg inl (by rw [pow_one] at this; exact this)
  obtain ⟨w, hw⟩ : ∃ w : PadicHodge.Γ p → DualNumber k, ∀ g, (r g).val 1 1 * w g = 1 :=
    ⟨fun g => (r g)⁻¹.val 1 1, fun g => by
      simpa [Matrix.mul_apply, h10] using congrFun (congrFun (r g).mul_inv 1) 1⟩
  have m : ∀ g h i, (r (g * h)).val i 1 = (r g).val i 0 * (r h).val 0 1 + (r g).val i 1 * (r h).val 1 1 := fun g h i => by
    rw [hom, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have wm : ∀ g h, w (g * h) = w g * w h := fun g h => by
    have a := hw (g * h)
    rw [m, h10, zero_mul, zero_add] at a
    linear_combination (w g * w h) * a - w (g * h) * ((r h).val 1 1 * w h) * hw g - w (g * h) * hw h
  obtain ⟨f, hf⟩ : ∃ f, 1 - (r f).val 0 0 * w f * inl (cy p k f)⁻¹ ≠ 0 := by
    by_contra! hn
    have a : (r g₁).val 0 0 * (r g₁).val 0 0 = inl ((ρ g₁).val.det * cy p k g₁) := by
      rw [← inl_mul_inl, ← hd]
      linear_combination -(r g₁).val 0 0 * (r g₁).val 1 1 * inl (cy p k g₁) * hn g₁ -
        (r g₁).val 0 0 ^ 2 * ((r g₁).val 1 1 * w g₁) * ci g₁ - (r g₁).val 0 0 ^ 2 * hw g₁
    have b : ((r g₁).val 0 0).fst ≠ 0 := fun b => (GeneralLinearGroup.det (ρ g₁)).ne_zero (by
      simpa [b] using (congrArg fst (hd g₁)).symm)
    have t : (2 : k) ≠ 0 := fun t => by
      have u : IsUnit ((2 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
        ((Nat.coprime_primes hp.out Nat.prime_two).2 (by omega)))
      exact (u.map (algebraMap ℤ_[p] k)).ne_zero (by rw [map_natCast, Nat.cast_ofNat, t])
    have a' := congrArg snd a
    rw [DualNumber.snd_mul, snd_inl] at a'
    exact mul_ne_zero t (mul_ne_zero b hg₁) (by linear_combination a')
  obtain ⟨e, he⟩ := ex_e hf
  refine ⟨c, fun g => by rw [hc, h10, fst_zero], fun g d => ⟨by rw [hc, h00 g d, fst_one], ?_⟩, fun t => ?_⟩
  · rw [hc, mul_comm]; simpa using congrArg fst (dc g d)
  have := unit (χ := fun g => (r g).val 0 0 * w g * inl (cy p k g)⁻¹) (C := fun g => (r g).val 0 1 * w g)
    (fun g d => by
      rw [h00 g d]
      linear_combination ci g + inl (cy p k g)⁻¹ * inl (cy p k g) * hw g - inl (cy p k g)⁻¹ * w g * dc g d)
    (fun g h => by
      rw [m, wm, ec]
      linear_combination (r g).val 0 1 * w g * hw h - (r g).val 0 0 * w g * (r h).val 0 1 * w h * ci g)
    U hU (fun g a => by rw [h0 g a, zero_mul])
    (t ∘ₗ (sndHom k k).toAddMonoidHom.toZModLinearMap p ∘ₗ LinearMap.mulLeft (ZMod p) e) f
  convert this using 2 with g
  change _ = t (e * _).snd
  beta_reduce
  rw [← mul_assoc, he, hc, hc, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right (b := (w g).fst) (by
    simpa using congrArg fst (hw g))]
  simp
end TotallyRealModularity.FontaineLaffaille.t
namespace TotallyRealModularity.FontaineLaffaille
theorem h1u (p : ℕ) [Fact p.Prime] : H1u p := t.h1u
theorem triOf (p : ℕ) [Fact p.Prime] : TriangularFlatImplication p := fun _ => t.tri'
end TotallyRealModularity.FontaineLaffaille
end
end
