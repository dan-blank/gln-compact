import Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.FixedVectorProjection
import Functoriality.SmallRank.Statements.SymplecticTransfer.FlatSectionStatements
import Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Functoriality.SmallRank.PadicGroups.LocalSections.OpenCell
section
open Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.LB
variable {H : Type} [Group H] {V : Type} [AddCommGroup V] [Module ℂ V]
theorem ofFn_ind {A B : Type} [Monoid A] [Monoid B] (R : A → B → Prop) (h1 : R 1 1)
    (hm : ∀ a b a' b', R a b → R a' b' → R (a * a') (b * b')) :
    (∀ a b (k : ℕ), R a b → R (a ^ k) (b ^ k)) ∧ ∀ (n : ℕ) (f : Fin n → A) (g : Fin n → B),
      (∀ i, R (f i) (g i)) → R (List.ofFn f).prod (List.ofFn g).prod := by
  refine ⟨fun a b k h => ?_, fun n => ?_⟩
  · induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ, pow_succ]; exact hm _ _ _ _ ih h
  · induction n with
    | zero => intro f g _; simpa using h1
    | succ n ih =>
      intro f g h
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
      exact hm _ _ _ _ (h 0) (ih _ _ fun i => h _)
structure Iw (J N N' : Subgroup H) (t : H) : Prop where
  le : N' ≤ N
  con : ∀ a ∈ J ⊓ N, t * a * t⁻¹ ∈ J ⊓ N
  fac : ∀ j ∈ J, ∃ a ∈ J ⊓ N', t⁻¹ * (a⁻¹ * j) * t ∈ J
  ev : ∀ u ∈ N', ∀ᶠ l : ℕ in atTop, t ^ l * u * (t ^ l)⁻¹ ∈ J
variable [TopologicalSpace H] [IsTopologicalGroup H]
theorem abs_mat {Z : Type} (π : Z → Representation ℂ H V) (π₀ : Representation ℂ H V)
    (hs : ∀ z, Smooth (π z)) (hs₀ : Smooth π₀) {J N : Subgroup H} (hJ : IsCompact (J : Set H))
    (h₀ : ∀ z, ∀ j ∈ J, π z j = π₀ j) (hfd : FiniteDimensional ℂ (fx π₀ J)) {n : ℕ} (t : Fin n → H)
    (N' : Fin n → Subgroup H) (hw : ∀ i, Iw J N (N' i) (t i)) (lam : Z → V →ₗ[ℂ] ℂ)
    (hl : ∀ z, ∀ a ∈ J ⊓ N, ∀ x, lam z (π z a x) = lam z x) (Q : (Z → ℂ) → Prop)
    (hQ : ∀ g x (φ : V →ₗ[ℂ] ℂ), Q fun z => φ (π z g x)) (hQ' : ∀ x, Q fun z => lam z x) (s : H) :
    ∃ (D : ℕ) (U : Fin n → Z → Matrix (Fin D) (Fin D) ℂ) (l : Z → Fin D → ℂ) (u : V → Z → Fin D → ℂ),
      (∀ i j j', Q fun z => U i z j j') ∧ (∀ j, Q fun z => l z j) ∧ (∀ x j, Q fun z => u x z j) ∧
      (∀ i z, ∀ e ∈ spectrum ℂ (U i z), e ≠ 0 →
        ∃ ξ, ξ ∉ cv (π z) (N' i) ∧ π z (t i) ξ - e • ξ ∈ cv (π z) (N' i)) ∧
      ∀ z x, π z s x ∈ fx (π z) J → ∀ a : Fin n → ℕ,
        lam z (π z ((List.ofFn fun i => t i ^ a i).prod * s) x) =
          l z ⬝ᵥ (List.ofFn fun i => U i z ^ a i).prod *ᵥ u x z := by
  obtain ⟨P, hP, hP'⟩ := exists_proj hs₀ hJ
  have hfx : ∀ z x, x ∈ fx (π z) J ↔ x ∈ fx π₀ J := fun z x =>
    forall₂_congr fun a ha => by rw [h₀ z a ha]
  let b := Module.finBasis ℂ (fx π₀ J)
  let T : Fin n → Z → Module.End ℂ (fx π₀ J) := fun i z => P ∘ₗ π z (t i) ∘ₗ (fx π₀ J).subtype
  have key : ∀ i z (w : fx π₀ J), (T i z w : V) - π z (t i) w ∈ cv (π z) (J ⊓ N' i) := fun i z w => by
    obtain ⟨e, he, h⟩ := mean (hs z) (A := J ⊓ N' i) hJ (π z (t i) w) fun j hj => by
      obtain ⟨a, ha, h⟩ := (hw i).fac j hj
      refine ⟨a, ha, ?_⟩
      rw [← pi_mul, show j * t i = a * t i * ((t i)⁻¹ * (a⁻¹ * j) * t i) by group, pi_mul,
        (hfx z w).2 w.2 _ h, pi_mul]
    have h1 := hP' _ (coinvariantsKer_congr (h₀ z) ▸ cv_mono inf_le_left h)
    rw [map_sub, hP ⟨e, (hfx z e).1 he⟩, sub_eq_zero] at h1
    exact (show (T i z w : V) = e from (congrArg Subtype.val h1).symm) ▸ h
  let R : Z → Module.End ℂ (fx π₀ J) → H → Prop := fun z S g =>
    (∀ a ∈ J ⊓ N, g * a * g⁻¹ ∈ J ⊓ N) ∧ ∀ w, (S w : V) - π z g w ∈ cv (π z) (J ⊓ N)
  have hR := fun z => ofFn_ind (R z) ⟨by simp, by simp⟩ fun S g S' g' h h' => ⟨fun a ha => by
      simpa [mul_assoc] using h.1 _ (h'.1 a ha), fun w => by
      have := add_mem (h.2 (S' w)) (action_mem_coinvariantsKer_of_conj h.1 (h'.2 w))
      rw [map_sub, ← pi_mul] at this
      simpa using this⟩
  have hT : ∀ z i, R z (T i z) (t i) := fun z i =>
    ⟨(hw i).con, fun w => cv_mono (inf_le_inf_left _ (hw i).le) (key i z w)⟩
  refine ⟨_, fun i z => LinearMap.toMatrixAlgEquiv b (T i z), fun z j => lam z (b j),
    fun x z => b.repr (P (π z s x)), fun i j j' => ?_, fun j => hQ' _, fun x j => ?_, fun i z e he e0 => ?_,
    fun z x hx a => ?_⟩
  · simpa [LinearMap.toMatrixAlgEquiv_apply, T] using hQ (t i) (b j') (b.coord j ∘ₗ P)
  · simpa using hQ s x (b.coord j ∘ₗ P)
  · rw [AlgEquiv.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum] at he
    obtain ⟨w, hw'⟩ := he.exists_hasEigenvector
    refine ⟨w, fun h => hw'.2 ?_, ?_⟩
    · have hev : ∀ᶠ l : ℕ in atTop, π z (t i ^ l) w ∈ cv (π z) J := by
        refine Submodule.span_induction (p := fun x _ => ∀ᶠ l : ℕ in atTop, π z (t i ^ l) x ∈ cv (π z) J)
          ?_ (by simp) (fun x y _ _ hx hy => ?_) (fun c x _ hx => ?_) h
        · rintro _ ⟨u, hu, ξ, rfl⟩
          filter_upwards [(hw i).ev u hu] with l hl
          have := action_sub_mem_coinvariantsKer (π := π z) hl (π z (t i ^ l) ξ)
          rwa [← pi_mul, inv_mul_cancel_right, pi_mul, ← map_sub] at this
        · filter_upwards [hx, hy] with l a b
          rw [map_add]; exact add_mem a b
        · filter_upwards [hx] with l a
          rw [map_smul]; exact Submodule.smul_mem _ _ a
      obtain ⟨l, hl⟩ := hev.exists
      have h1 := add_mem (cv_mono inf_le_left (((hR z).1 _ _ l (hT z i)).2 w)) hl
      rw [sub_add_cancel, hw'.pow_apply] at h1
      have h2 := eq_zero_of_fixed_of_mem_coinvariantsKer (hs z) hJ ((hfx z _).2 (e ^ l • w).2) h1
      simpa [e0] using h2
    · have := neg_mem (cv_mono inf_le_right (key i z w))
      rw [hw'.apply_eq_smul] at this
      simpa using this
  · have h1 := ((hR z).2 n _ _ fun i => (hR z).1 _ _ (a i) (hT z i)).2 ⟨_, (hfx z _).1 hx⟩
    have h2 : lam z _ = 0 := coinvariantsKer_le₂ (S := LinearMap.ker (lam z)) (fun a ha ξ => by
      simp [hl z a ha]) h1
    rw [map_sub, sub_eq_zero] at h2
    rw [pi_mul, ← h2]
    beta_reduce
    rw [hP ⟨_, (hfx z _).1 hx⟩]
    have h3 : (List.ofFn fun i => LinearMap.toMatrixAlgEquiv b (T i z) ^ a i).prod =
        LinearMap.toMatrix b b (List.ofFn fun i => T i z ^ a i).prod := by
      change _ = LinearMap.toMatrixAlgEquiv b _
      rw [map_list_prod, List.map_ofFn]
      simp [Function.comp_def]
    rw [h3, LinearMap.toMatrix_mulVec_repr]
    generalize (List.ofFn fun i => T i z ^ a i).prod _ = y
    conv_lhs => rw [← b.sum_repr y, Submodule.coe_sum, map_sum]
    simp [dotProduct, mul_comm]
theorem jacEig_of {X : Type} [AddCommGroup X] [Module ℂ X] {𝒲 : Submodule ℂ (H → X)} (π : Representation ℂ H V)
    (T : V →ₗ[ℂ] (H → X)) (hi : Function.Injective T) (hr : ∀ f, f ∈ 𝒲 ↔ ∃ x, T x = f)
    (hT : ∀ g x, T (π g x) = rt g (T x)) {N : Subgroup H} {t : H} {e : ℂ}
    (h : ∃ ξ, ξ ∉ cv π N ∧ π t ξ - e • ξ ∈ cv π N) : JacEig 𝒲 N t e := by
  obtain ⟨ξ, h1, h2⟩ := h
  have : Submodule.span ℂ {x | ∃ u ∈ N, ∃ ξ ∈ 𝒲, x = rt u ξ - ξ} = (cv π N).map T := by
    rw [cv, Submodule.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨u, hu, ξ, hξ, rfl⟩
      obtain ⟨y, rfl⟩ := (hr ξ).1 hξ
      exact ⟨_, ⟨u, hu, y, rfl⟩, by simp [hT]⟩
    · rintro ⟨_, ⟨u, hu, y, rfl⟩, rfl⟩
      exact ⟨u, hu, T y, (hr _).2 ⟨y, rfl⟩, by simp [hT]⟩
  refine ⟨T ξ, (hr _).2 ⟨ξ, rfl⟩, ?_, ?_⟩
  · rw [this]
    rintro ⟨y, hy, e⟩
    exact h1 (hi e ▸ hy)
  · rw [this]
    exact ⟨_, h2, by simp [hT]⟩
end SymplecticTransfer.LB
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.LB
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
section cj
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def Cj (w : ι → ℤ) (g : Matrix ι ι (Fv F v)) : Matrix ι ι (Fv F v) :=
  of fun a b => (unif v ^ (w a - w b)).val * g a b
theorem norm_torusConj_sub_one (w : ι → ℤ) (g : Matrix ι ι (Fv F v)) (a b) :
    ‖(Cj w g - 1) a b‖ = qv v ^ (w b - w a) * ‖(g - 1) a b‖ := by
  have : (Cj w g - 1) a b = (unif v ^ (w a - w b)).val * (g - 1) a b := by
    by_cases h : a = b
    · subst h; simp [Cj]
    · simp [Cj, h]
  rw [this, norm_mul, norm_unif_zpow, neg_sub]
theorem residueCard_inv_pow (m : ℕ) : (qv v)⁻¹ ^ m = qv v ^ (-(m : ℤ)) := by simp
theorem cong_torusConj_of_norm_le {w : ι → ℤ} {g : Matrix ι ι (Fv F v)} {m : ℕ} (h : Cong v m g)
    (h' : ∀ a b, w a < w b → ‖(g - 1) a b‖ ≤ qv v ^ (w a - w b - m)) : Cong v m (Cj w g) := fun a b => by
  rw [norm_torusConj_sub_one, residueCard_inv_pow]
  have hp := residueCard_pos₃ v
  rcases lt_or_ge (w a) (w b) with e | e
  · refine (mul_le_mul_of_nonneg_left (h' a b e) (by positivity)).trans_eq ?_
    rw [← zpow_add₀ hp.ne']; congr 1; ring
  · refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (residueCard_inv_pow (v := v) m ▸ h a b)
    exact zpow_le_one_of_nonpos₀ (one_lt_residueCard₇ v).le (by omega)
theorem cong_torusConj_of_eq_zero {w : ι → ℤ} {g : Matrix ι ι (Fv F v)} {m : ℕ} (h : Cong v m g)
    (h' : ∀ a b, w a < w b → g a b = 0) : Cong v m (Cj w g) := cong_torusConj_of_norm_le h fun a b e => by
  have hp := residueCard_pos₃ v
  have : a ≠ b := by rintro rfl; simp at e
  simp [h' a b e, this]; positivity
theorem exists_level_cong_torusConj (w : ι → ℤ) (m : ℕ) : ∃ m', m ≤ m' ∧ ∀ g : Matrix ι ι (Fv F v), Cong v m' g → Cong v m (Cj w g) := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun p : ι × ι => (w p.1 - w p.2).toNat).bddAbove
  refine ⟨m + M, by omega, fun g h => cong_torusConj_of_norm_le (h.mono (by omega)) fun a b e => (h a b).trans ?_⟩
  have : (w b - w a).toNat ≤ M := hM ⟨(b, a), rfl⟩
  rw [residueCard_inv_pow]
  exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by push_cast; omega)
theorem cong_ev {w : ι → ℤ} {g : Matrix ι ι (Fv F v)} (h : Rad w g) (m : ℕ) :
    ∀ᶠ l : ℕ in atTop, Cong v m (Cj (l • w) g) := by
  simp only [Cong, eventually_all]
  intro a b
  have hp := pow_pos (inv_residueCard_pos₂ v) m
  rcases le_or_gt (w a) (w b) with e | e
  · exact .of_forall fun l => by rw [norm_torusConj_sub_one]; simpa [h a b e] using hp.le
  · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_residueCard_pos₂ v).le (inv_residueCard_lt_one₂ v)).mul_const ‖(g - 1) a b‖
    rw [zero_mul] at this
    filter_upwards [this.eventually (ge_mem_nhds hp)] with l hl
    rw [norm_torusConj_sub_one]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hl
    rw [residueCard_inv_pow]
    refine zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le ?_
    simp only [Pi.smul_apply, nsmul_eq_mul]
    nlinarith [(Nat.cast_nonneg l : (0 : ℤ) ≤ l)]
end cj
theorem t_conj (w : Fin n → ℤ) (g : GL (Fin n) (Fv F v)) :
    (tμ n v w * g * (tμ n v w)⁻¹).val = Cj w g.val := by
  refine Matrix.ext fun a b => ?_
  rw [tμ, diagonalGL_conj_val, Cj, of_apply, _root_.zpow_sub, Units.val_mul]; ring
theorem principalCongruenceSubgroupGL_radical_factorization {m : ℕ} (hm : 0 < m) {w : Fin n → ℤ} (hw : ∀ a b, w a ≤ w b + 1) {j}
    (hj : j ∈ PrincipalCongruenceSubgroupGL v (Fin n) m) : ∃ a ∈ PrincipalCongruenceSubgroupGL v (Fin n) m ⊓ unipotentRadicalGL w _,
      (tμ n v w)⁻¹ * (a⁻¹ * j) * tμ n v w ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := by
  let B : Matrix (Fin n) (Fin n) (Fv F v) := of fun a b => if w b < w a then j.val a b else 0
  have hB : B * B = 0 := by
    refine Matrix.ext fun a b => ?_
    rw [mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    have := hw a b
    simp only [B, of_apply]; split_ifs <;> simp; omega
  have hp := pow_pos (inv_residueCard_pos₂ v) m
  have nB : ∀ a b, ‖B a b‖ ≤ (qv v)⁻¹ ^ m := fun a b => by
    simp only [B, of_apply]; split_ifs with h
    · have : a ≠ b := by rintro rfl; simp at h
      simpa [this] using hj.1 a b
    · simpa using hp.le
  let A : GL (Fin n) (Fv F v) := ⟨1 + B, 1 - B, by simp [mul_sub, add_mul, hB], by simp [sub_mul, mul_add, hB]⟩
  have hA : A ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := (mem_principalCongruenceSubgroupGL_pos hm).2 fun a b => by simpa [A] using nB a b
  refine ⟨A, ⟨hA, mem_unipotentRadicalGL.2 fun a b h => by simp [A, B, h.not_gt]⟩, ?_⟩
  have := t_conj (-w) (A⁻¹ * j)
  rw [tμ_neg, inv_inv] at this
  rw [mem_principalCongruenceSubgroupGL_pos hm, this]
  refine cong_torusConj_of_norm_le (mul_mem (inv_mem hA) hj).1 fun a b h => ?_
  have e : (A⁻¹ * j).val - 1 = (j.val - 1 - B) - B * (j.val - 1) := by
    change (1 - B) * j.val - 1 = _; noncomm_ring
  simp only [Pi.neg_apply, neg_lt_neg_iff] at h
  have : a ≠ b := by rintro rfl; simp at h
  have e2 : (j.val - 1 - B) a b = 0 := by simp [B, h, this]
  rw [e, Matrix.sub_apply, e2, zero_sub, norm_neg]
  refine (norm_mul_entry_le_nonarchimedean hp.le hp.le nB hj.1 a b).trans ?_
  rw [← pow_add, residueCard_inv_pow]
  have := hw a b
  exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by simp only [Pi.neg_apply]; push_cast; omega)
theorem iwahori_factorization_generalLinear {m : ℕ} (hm : 0 < m) {w : Fin n → ℤ} (ha : Antitone w) (hw : ∀ a b, w a ≤ w b + 1) :
    Iw (PrincipalCongruenceSubgroupGL v (Fin n) m) (unitriangularSubgroup _ _) (unipotentRadicalGL w _) (tμ n v w) where
  le u hu i j h := mem_unipotentRadicalGL.1 hu i j (ha h)
  con a h := ⟨(mem_principalCongruenceSubgroupGL_pos hm).2 (t_conj w a ▸ cong_torusConj_of_eq_zero h.1.1 fun i j e => by
    have : j < i := lt_of_not_ge fun h => (ha h).not_gt e
    rw [(h.2 : UniT a) i j this.le, one_apply_ne this.ne']), UniT.conj_diagonalGL h.2 _⟩
  fac j hj := principalCongruenceSubgroupGL_radical_factorization hm hw hj
  ev u hu := by
    filter_upwards [cong_ev (mem_unipotentRadicalGL.1 hu) m] with l hl
    rwa [← tμ_nsmul, mem_principalCongruenceSubgroupGL_pos hm, t_conj]
theorem fundamentalCoweight_antitone₃ (i : ℕ) : Antitone (om n i) := fun a b h => by
  have : (a : ℕ) ≤ b := h
  simp only [om]; split_ifs <;> omega
theorem fundamentalCoweight_le_add_one (i : ℕ) (a b) : om n i a ≤ om n i b + 1 := by simp only [om]; split_ifs <;> omega
end SymplecticTransfer.LB
end
end
