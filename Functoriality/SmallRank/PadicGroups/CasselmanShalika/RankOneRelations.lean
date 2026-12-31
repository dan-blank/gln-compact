import Functoriality.SmallRank.PadicGroups.CasselmanShalika.RootSubgroups
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n} {μ ν lam : Fin n → ℤ}
  {X V : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (Sp n (Fv F v)) V} (hs : Smooth π)
abbrev T (v : Pl F) (μ : Fin n → ℤ) : Sp n (Fv F v) := mS (tμ n v μ)
theorem T_add : T v (μ + ν) = T v μ * T v ν := by rw [T, tμ_add, siegelLevi_mul]
theorem T_val : (T v μ).val = diagonal fun a => ϖ v (wtL μ a) := torusElement_val_eq_diagonal_unif_zpow μ
theorem wt_add (i) : wtL (μ + ν) i = wtL μ i + wtL ν i := by cases i <;> simp [wtL, add_comm]
theorem wt_nsmul (k : ℕ) (i) : wtL (k • μ) i = k * wtL μ i := by cases i <;> simp [wtL]
def Dom (μ : Fin n → ℤ) : Prop := ∀ i j, pp i < pp j → wtL μ i ≤ wtL μ j
theorem Dom.add (h : Dom μ) (h' : Dom ν) : Dom (μ + ν) := fun i j l => by
  rw [wt_add, wt_add]; exact add_le_add (h i j l) (h' i j l)
theorem Mon.T {g : Sp n (Fv F v)} {σ d} (M : Mon g σ d) (h : ∀ i, wtL ν i = wtL μ (σ i)) : g * T v μ = T v ν * g :=
  Subtype.ext (Matrix.ext fun i j => by
    rw [mul_val, mul_val, T_val, T_val, mul_diagonal, diagonal_mul, h, mul_comm]
    by_cases e : j = σ i
    · rw [e]
    · simp [norm_eq_zero.1 ((M.1 i j).trans (if_neg e))])
theorem T_X (h : a ≠ b) (c : Fv F v) : T v μ * SymplecticRootElement h c = SymplecticRootElement h (ϖ v (wtL μ a - wtL μ b) * c) * T v μ :=
  Subtype.ext (Matrix.ext fun i j => by
    rw [mul_val, mul_val, T_val, mul_diagonal, diagonal_mul, rootElement_Xr_val_apply, rootElement_Xr_val_apply, mul_add, add_mul]
    congr 1
    · by_cases e : i = j
      · rw [e, mul_comm]
      · simp [one_apply_ne e]
    · split_ifs with e e
      · rw [e.1, e.2, mul_right_comm, ← ϖ_add, sub_add_cancel]
      · rw [e.1, e.2, doubledWeight_swap, doubledWeight_swap, show -wtL μ b = wtL μ a - wtL μ b + -wtL μ a by ring, ϖ_add]; ring
      · simp)
def IsIwahoriReflectionFixed (π : Representation ℂ (Sp n (Fv F v)) V) (h : a ≠ b) (y : V) : Prop := y ∈ fx π (IwahoriSubgroupSp v n) ∧ π (Sw h 1) y = y
theorem translate_fixed_of_conj_mem_iwahori {g k : Sp n (Fv F v)} {y : V} (hy : y ∈ fx π (IwahoriSubgroupSp v n)) (h : g⁻¹ * k * g ∈ IwahoriSubgroupSp v n) : π k (π g y) = π g y := by
  rw [← pi_mul, show k * g = g * (g⁻¹ * k * g) by group, pi_mul, hy _ h]
def IsIntegralUnipotentInvariant (π : Representation ℂ (Sp n (Fv F v)) V) (L : V →ₗ[ℂ] X) : Prop :=
  ∀ u ∈ BorelUnipotentRadicalSp v n, u ∈ IwahoriSubgroupSp v n → ∀ z, L (π u z) = L z
theorem IsIntegralUnipotentInvariant.low {L : V →ₗ[ℂ] X} (h : IsIntegralUnipotentInvariant π L) {w : V} (H : ∀ l ∈ IwahoriSubgroupSp v n, Low l → π l w = w) : L (ej hs I_cpt w) = L w :=
  master hs I_cpt L w fun j hj => by
    obtain ⟨u, a, b, l, c, d, rfl⟩ := fact hj
    rw [pi_mul, h u a b, H l c d]
theorem iwahoriAverage_torus_translate {g : Sp n (Fv F v)} (h : Bd (Pg 1 (wtL (-μ))) g) (z : V) :
    ej hs I_cpt (π (T v μ) (π g z)) = ej hs I_cpt (π (T v μ) z) := by
  have := (mon_t (-μ)).bd h
  rw [tμ_neg, siegelLevi_inv, inv_inv] at this
  rw [← ej_apply_translate hs I_cpt this (π (T v μ) z), ← pi_mul, ← pi_mul, inv_mul_cancel_right]
theorem wt_neg (i) : wtL (-μ) i = -wtL μ i := by cases i <;> simp [wtL]
theorem Dom.kn (h : Dom μ) : IsIntegralUnipotentInvariant π (ej hs I_cpt ∘ₗ π (T v μ)) := fun u hu hI z => iwahoriAverage_torus_translate hs (bd_of fun i j => by
  have N := npos (n := n)
  rcases lt_trichotomy (pp i) (pp j) with l | l | l
  · exact .inl (by rw [mem_unipotentRadicalSp.1 hu i j (indexPosition_le_iff_borelWeight_le.1 l.le), one_apply_ne (eq_iff_indexPosition_eq.not.2 l.ne)])
  · exact .inr ⟨0, by simpa using (mem_I.1 hI).1 i j, by simp [eq_iff_indexPosition_eq.2 l]⟩
  · exact .inr ⟨0, by simpa using (mem_I.1 hI).1 i j, by
      have := h j i l; simp only [Pg, wt_neg, Equiv.Perm.one_apply]; nlinarith⟩) z
theorem low_bd {P : SymplecticIndex₂ n → ℤ} {l : Sp n (Fv F v)} (hl : l ∈ IwahoriSubgroupSp v n) (h : Low l)
    (H : ∀ i j, pp i < pp j → l.val i j = 0 ∨ -(2 * n : ℤ) ≤ P i - P j) : Bd P l := bd_of fun i j => by
  rcases lt_trichotomy (pp i) (pp j) with e | e | e
  · exact (H i j e).imp_right fun x => ⟨-1, by simpa using (mem_I.1 hl).2 i j e, by linarith⟩
  · exact .inr ⟨0, by simpa using (mem_I.1 hl).1 i j, by simp [eq_iff_indexPosition_eq.2 e]⟩
  · exact .inl (h i j e)
theorem Dom.low (h : Dom μ) {y : V} (hy : y ∈ fx π (IwahoriSubgroupSp v n)) {L : V →ₗ[ℂ] X} (hL : IsIntegralUnipotentInvariant π L) :
    L (ej hs I_cpt (π (T v μ) y)) = L (π (T v μ) y) := hL.low hs fun l a b => translate_fixed_of_conj_mem_iwahori hy ((mon_t μ).bd
  (low_bd a b fun i j e => .inr (by
    have := h i j e; have := indexPosition_bounds i; have := indexPosition_bounds j; have N := npos (n := n)
    simp only [Pg, Equiv.Perm.one_apply]; nlinarith)))
theorem monomial_rootReflectionElement (h : a ≠ b) : Mon (Sw h (1 : Fv F v)) (τ h) fun _ => 0 := by simpa [ϖ_zero] using mon_S (v := v) h 0
def rf (h : a ≠ b) (μ : Fin n → ℤ) : Fin n → ℤ := fun i => wtL μ (τ h (.inl i))
theorem weight_rootReflection (h : a ≠ b) (i) : wtL (rf h μ) i = wtL μ (τ h i) := by
  cases i with
  | inl i => rfl
  | inr i => exact (doubledWeight_swap μ _).symm.trans (congrArg _ (τ_swap h (.inl i)).symm)
theorem rf_apply_eq_sub_weight_mul (h : a ≠ b) (i) : rf h μ i = μ i - (wtL μ a - wtL μ b) * ε a b (.inl i) :=
  P_τ h (P := wtL μ) (C := 0) (by simp [doubledWeight_swap]) (.inl i)
theorem IsIwahoriReflectionFixed.T {h : a ≠ b} {y : V} (hy : IsIwahoriReflectionFixed π h y) (μ) : π (Sw h 1 * T v μ) y = π (T v (rf h μ)) y := by
  rw [(monomial_rootReflectionElement h).T (weight_rootReflection h), pi_mul, hy.2]
theorem τ_a (h : a ≠ b) : τ h a = b := if_pos rfl
theorem τ_b (h : a ≠ b) : τ h b = a := by simpa only [τ_a] using τ_τ h a
theorem IsSimpleAffineRoot.τlt (r : IsSimpleAffineRoot a b 0) {i j} (l : pp i < pp j) :
    pp (τ r.ne i) < pp (τ r.ne j) ∨ i = b ∧ j = a ∨ i = a.swap ∧ j = b.swap := by
  have t : ∀ i, pp (τ r.ne i) = pp i - ε a b i := fun i => by simpa [CasselmanShalikaSymplectic.Pg] using congrFun r.alcovePoint_simpleReflection i
  have := r.eq
  rcases r.exc i j with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨-, -, e⟩
  · omega
  · simp only [indexPosition_swap] at l; omega
  · rw [t, t]; exact e l
theorem IsSimpleAffineRoot.PS (r : IsSimpleAffineRoot a b 0) (lam : Fin n → ℤ) : ∃ P, (∀ k : Sp n (Fv F v), Bd P k →
    (Sw r.ne 1 * T v lam)⁻¹ * k * (Sw r.ne 1 * T v lam) ∈ IwahoriSubgroupSp v n) ∧ (∀ i, P i.swap = 1 - 2 * n - P i) ∧
    (∀ i, P i = pp (τ r.ne i) - 2 * n * wtL lam (τ r.ne i)) ∧ P b - P a = 1 - 2 * n * (wtL lam a - wtL lam b) :=
  have M := (monomial_rootReflectionElement (v := v) r.ne).mul (mon_t lam)
  ⟨_, fun k => M.bd, M.sym, fun i => by simp [CasselmanShalikaSymplectic.Pg], by have := r.eq; simp only [CasselmanShalikaSymplectic.Pg, one_mul, τ_a, τ_b]; linarith⟩
theorem IsSimpleAffineRoot.isIwahoriReflectionFixed_add_smul_average (r : IsSimpleAffineRoot a b 0) {y : V} (hy : y ∈ fx π (IwahoriSubgroupSp v n)) :
    IsIwahoriReflectionFixed π r.ne (y + qc v • ej hs I_cpt (π (Sw r.ne 1) y)) :=
  ⟨add_mem hy (Submodule.smul_mem _ _ (ej_mem_fx _ _ _)), by simpa [IsSimpleAffineRoot.R, ϖ_zero] using (r.R v).reflection_fixes_iwahori_symmetrization hs I_cpt hy⟩
theorem IsIwahoriReflectionFixed.smul {h : a ≠ b} {y : V} (hy : IsIwahoriReflectionFixed π h y) (c : ℂ) : IsIwahoriReflectionFixed π h (c • y) :=
  ⟨Submodule.smul_mem _ _ hy.1, by rw [map_smul, hy.2]⟩
theorem IsSimpleAffineRoot.inv (r : IsSimpleAffineRoot a b 0) (e : wtL μ a = wtL μ b) {y : V} (hy : IsIwahoriReflectionFixed π r.ne y) :
    IsIwahoriReflectionFixed π r.ne (ej hs I_cpt (π (T v μ) y)) := by
  have h1 := (r.R v).step hs I_cpt (π (T v μ) y) fun u l => by
    have := T_X (v := v) (μ := μ) r.ne (ϖ v 0 * u)
    rw [e, sub_self, ϖ_zero, one_mul, one_mul] at this
    simp only [IsSimpleAffineRoot.R, ϖ_zero, one_mul]
    rw [← pi_mul, ← this, pi_mul, hy.1 _ (by simpa [ϖ_zero] using r.xI l)]
  have h2 : rf r.ne μ = μ := funext fun i => by simp [rf_apply_eq_sub_weight_mul, e]
  have := r.isIwahoriReflectionFixed_add_smul_average hs (ej_mem_fx hs I_cpt (π (T v μ) y))
  simp only [IsSimpleAffineRoot.R, ϖ_zero] at h1
  rw [h1, ← pi_mul, hy.T, h2] at this
  have q : (1 + qc v) ≠ 0 := by
    have := residueCard_pos₃ v; rw [qc]; exact_mod_cast (show (1 + qv v) ≠ 0 by positivity)
  convert this.smul (1 + qc v)⁻¹ using 1
  rw [eq_inv_smul_iff₀ q]; module
theorem IsSimpleAffineRoot.sum (r : IsSimpleAffineRoot a b 0) (e : 1 ≤ wtL lam a - wtL lam b) {y : V} (hy : IsIwahoriReflectionFixed π r.ne y) :
    IsIwahoriReflectionFixed π r.ne (qc v • ej hs I_cpt (π (T v lam) y) + ej hs I_cpt (π (T v (rf r.ne lam)) y)) := by
  have h1 := (r.R v).iwahoriProjection_reflection_relation hs I_cpt (π (T v lam) y) fun u l => by
    simp only [IsSimpleAffineRoot.R, ϖ_zero]
    rw [reflection_conj_rootElement _ one_ne_zero]
    refine translate_fixed_of_conj_mem_iwahori hy.1 ((mon_t lam).bd (bd_X (m := 0) _ (mon_t (v := v) lam).sym (by simp [l]) ?_))
    have := r.eq; have := npos (n := n); simp only [CasselmanShalikaSymplectic.Pg, Equiv.Perm.one_apply]; nlinarith
  have := r.isIwahoriReflectionFixed_add_smul_average hs (ej_mem_fx hs I_cpt (π (T v lam) y))
  simp only [IsSimpleAffineRoot.R, ϖ_zero] at h1
  rw [h1, ← pi_mul, hy.T] at this
  convert this using 1; module
def ev (a : SymplecticIndex₂ n) : Fin n → ℤ := fun i => if .inl i = a then 1 else if .inl i = a.swap then -1 else 0
theorem wt_ev (a i : SymplecticIndex₂ n) : wtL (ev a) i = if i = a then 1 else if i = a.swap then -1 else 0 := by
  rcases i with i | i <;> rcases a with a | a <;> simp [wtL, ev] <;> split_ifs <;> simp
end LocalHarmonicAnalysis.CasselmanShalikaSymplectic
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n} {μ ν lam : Fin n → ℤ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Sp n (Fv F v)) V} (hs : Smooth π)
  {ψ : AddChar (Fv F v) Circle} {Λ : V →ₗ[ℂ] ℂ}
theorem extend {L Γ : Type} [AddCommGroup L] [Group Γ] (D : L → Prop) (U : L → Γ) (add : ∀ a b, D a → D b → D (a + b))
    (hU : ∀ a b, D a → D b → U (a + b) = U a * U b) (ex : ∀ a, ∃ b, D b ∧ D (a + b)) :
    ∃ u : Multiplicative L →* Γ, ∀ a, D a → u (.ofAdd a) = U a := by
  choose k k1 k2 using ex
  have cm : ∀ a b, D a → D b → U a * U b = U b * U a := fun a b x y => by rw [← hU a b x y, add_comm, hU b a y x]
  have H : ∀ a b, D b → D (a + b) → U (a + k a) * (U (k a))⁻¹ = U (a + b) * (U b)⁻¹ := fun a b x y => by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, show (U (k a))⁻¹ * U b = U b * (U (k a))⁻¹ from
      (Commute.inv_left (cm _ _ (k1 a) x)), ← mul_assoc, mul_inv_eq_iff_eq_mul, ← hU _ _ (k2 a) x, ← hU _ _ y (k1 a),
      add_right_comm]
  refine ⟨MonoidHom.mk' (fun a => U (a.toAdd + k a.toAdd) * (U (k a.toAdd))⁻¹) fun a b => ?_, fun a h => ?_⟩
  · have e : a.toAdd + b.toAdd + (k a.toAdd + k b.toAdd) = a.toAdd + k a.toAdd + (b.toAdd + k b.toAdd) := by abel
    rw [toAdd_mul, H _ _ (add _ _ (k1 _) (k1 _)) (e ▸ add _ _ (k2 _) (k2 _)), e, hU _ _ (k2 _) (k2 _),
      add_comm (k _), hU _ _ (k1 _) (k1 _), _root_.mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (U _) (U _)⁻¹,
      ← mul_assoc (U _)⁻¹, Commute.inv_left (cm _ _ (k1 _) (k2 _))]
  · show U (a + k a) * (U (k a))⁻¹ = _
    rw [hU _ _ h (k1 a), mul_inv_cancel_right]
def hρ (μ : Fin n → ℤ) : ℤ := ∑ i : Fin n, ((n : ℤ) - i) * μ i
theorem hρ_add : hρ (μ + ν) = hρ μ + hρ ν := by simp [hρ, mul_add, Finset.sum_add_distrib]
theorem hρ_ev (a : SymplecticIndex₂ n) : hρ (ev a) = wtB n a := by cases a <;> simp [hρ, ev, wtB]
theorem wt_inj (h : ∀ i, wtL μ i = wtL ν i) : μ = ν := funext fun i => h (.inl i)
theorem IsSimpleAffineRoot.wt (r : IsSimpleAffineRoot a b 0) : if b = a.swap then wtB n a = 1 else wtB n a = wtB n b + 1 := by
  have e := r.eq
  rcases a with a | a <;> rcases b with b | b <;> have := a.2 <;> have := b.2 <;>
    simp only [pp, ρ_l, ρ_r] at e <;> simp [wtB, Fin.ext_iff] <;> (try split_ifs) <;> omega
def ζ (h : a ≠ b) : Fin n → ℤ := lB n + rf h (lB n)
theorem wt_ζ (h : a ≠ b) (i) : wtL (ζ h) i = wtB n i + wtB n (τ h i) := by rw [ζ, wt_add, weight_rootReflection, weight_borelCocharacter]
theorem IsSimpleAffineRoot.dom (r : IsSimpleAffineRoot a b 0) (h : wtL μ b ≤ wtL μ a) : ∀ᶠ k : ℕ in atTop, Dom (k • ζ r.ne + μ) := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => (eventually_ge_atTop (wtL μ i - wtL μ j).toNat).mono
    fun k hk l => ?_
  simp only [wt_add, wt_nsmul, wt_ζ]
  rcases r.τlt l with x | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := indexPosition_lt_iff_borelWeight_lt.1 l; have := indexPosition_lt_iff_borelWeight_lt.1 x; have : wtL μ i - wtL μ j ≤ k := by omega
    nlinarith
  · rw [τ_a, τ_b]; linarith
  · simp only [τ_swap, τ_a, τ_b, doubledWeight_swap]; linarith
theorem eventually_dominant_add_smul (μ : Fin n → ℤ) (m : ℤ) : ∀ᶠ k : ℕ in atTop, ∀ i j, pp i < pp j → wtL (k • lB n + μ) i + m ≤ wtL (k • lB n + μ) j := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => (eventually_ge_atTop (wtL μ i + m - wtL μ j).toNat).mono
    fun k hk l => ?_
  simp only [wt_add, wt_nsmul, weight_borelCocharacter]
  have := indexPosition_lt_iff_borelWeight_lt.1 l; have : wtL μ i + m - wtL μ j ≤ k := by omega
  nlinarith
def IwahoriTorusOperator (μ : Fin n → ℤ) : Module.End ℂ (fx π (IwahoriSubgroupSp v n)) :=
  qc v ^ hρ μ • LinearMap.codRestrict _ (ej hs I_cpt ∘ₗ π (T v μ) ∘ₗ (fx π (IwahoriSubgroupSp v n)).subtype) fun _ => ej_mem_fx hs I_cpt _
theorem iwahoriTorusOperator_val (μ) (y : fx π (IwahoriSubgroupSp v n)) : (IwahoriTorusOperator hs μ y : V) = qc v ^ hρ μ • ej hs I_cpt (π (T v μ) y) := rfl
theorem exθ [FiniteDimensional ℂ (fx π (IwahoriSubgroupSp v n))] : ∃ θ : Multiplicative (Fin n → ℤ) →* Module.End ℂ (fx π (IwahoriSubgroupSp v n)),
    ∀ μ, Dom μ → θ (.ofAdd μ) = IwahoriTorusOperator hs μ := by
  have un : ∀ μ, IsUnit (IwahoriTorusOperator hs μ) := fun μ => (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot'.2 fun y e =>
    Subtype.ext ((mon_t μ).inj hs _ y.2 ((smul_eq_zero.1 (congrArg Subtype.val e)).resolve_left (zpow_ne_zero _ qc_ne))))
  obtain ⟨u, hu⟩ := extend Dom (fun μ => (un μ).unit) (fun _ _ => Dom.add) (fun μ ν x y => Units.ext (LinearMap.ext fun z =>
    Subtype.ext (by
      have := y.low hs z.2 (x.kn hs)
      simp only [LinearMap.comp_apply] at this
      simp only [Units.val_mul, IsUnit.unit_spec, Module.End.mul_apply, iwahoriTorusOperator_val, map_smul]
      rw [this, ← pi_mul, ← T_add, hρ_add, zpow_add₀ qc_ne, mul_smul]))) fun μ => by
    obtain ⟨k, x, y⟩ := ((eventually_dominant_add_smul μ 0).and (eventually_dominant_add_smul (n := n) 0 0)).exists
    exact ⟨k • lB n, by simpa only [add_zero, Dom] using y, by rw [add_comm]; simpa only [add_zero, Dom] using x⟩
  exact ⟨(Units.coeHom _).comp u, fun μ h => congrArg Units.val (hu μ h)⟩
end LocalHarmonicAnalysis.CasselmanShalikaSymplectic
end
end
