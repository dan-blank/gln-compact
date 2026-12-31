import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.CyclotomicHypotheses
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.CyclotomicTower
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.TraceIdentity
import Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.ChoiceOfFieldsNoncongruent
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.ChoiceOfFields
import Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.TracesInFiniteField
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice DworkFamily.F.ChoiceOfFields DworkFamily.Q.InitialDataTwoPrimeModulus

structure IsPrimeDivisorOfSquarefree (N e : ℕ) : Prop where
  ep : e.Prime
  eN : e ∣ N
  sq : Squarefree N

namespace IsPrimeDivisorOfSquarefree
variable {N e : ℕ}

lemma Npos (h : IsPrimeDivisorOfSquarefree N e) : 0 < N := Nat.pos_of_ne_zero h.sq.ne_zero
lemma Neq (h : IsPrimeDivisorOfSquarefree N e) : N = e * (N / e) := (Nat.mul_div_cancel' h.eN).symm
lemma prime_factor_le_level (h : IsPrimeDivisorOfSquarefree N e) : e ≤ N := Nat.le_of_dvd h.Npos h.eN
end IsPrimeDivisorOfSquarefree

lemma not_mem_N {N : ℕ} (sq : Squarefree N) {P : Ideal Zb} (hP : P.IsMaximal)
    (h : ∀ t : ℕ, t.Prime → t ∣ N → (t : Zb) ∉ P) : (N : Zb) ∉ P := fun m => by
  rw [← Nat.prod_primeFactors_of_squarefree sq, Nat.cast_prod] at m
  obtain ⟨t, ht, m'⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hP.isPrime)).1 m
  exact h t (Nat.prime_of_mem_primeFactors ht) (Nat.dvd_of_mem_primeFactors ht) m'

lemma exists_mul_rootsOfUnity_of_coprime {e M : ℕ} (cop : e.Coprime M) (pos : 0 < e * M) {z : Qb} (hz : z ^ (e * M) = 1) :
    ∃ x y : Qb, x ^ e = 1 ∧ y ^ M = 1 ∧ z = x * y := by
  have z0 : z ≠ 0 := fun e' => by
    rw [e', zero_pow pos.ne'] at hz
    exact zero_ne_one hz
  have bez := Nat.gcd_eq_gcd_ab e M
  rw [cop] at bez
  set A := Nat.gcdA e M
  set B := Nat.gcdB e M
  have hN : z ^ ((e : ℤ) * M) = 1 := by
    have : ((e : ℤ) * M) = ((e * M : ℕ) : ℤ) := by push_cast; ring
    rw [this, zpow_natCast, hz]
  refine ⟨z ^ ((M : ℤ) * B), z ^ ((e : ℤ) * A), ?_, ?_, ?_⟩
  · rw [← zpow_natCast, ← zpow_mul, show (M : ℤ) * B * e = (e : ℤ) * M * B by ring, zpow_mul, hN, one_zpow]
  · rw [← zpow_natCast, ← zpow_mul, show (e : ℤ) * A * M = (e : ℤ) * M * A by ring, zpow_mul, hN, one_zpow]
  · rw [← zpow_add₀ z0, show (M : ℤ) * B + e * A = 1 by push_cast at bez; linarith, zpow_one]

lemma exists_mem_agree_on_rootsOfUnity_of_inertia {N : ℕ} (sq : Squarefree N) (H : Subgroup G)
    (hH : ∀ (t : ℕ) (P : Ideal Zb), t.Prime → t ∣ N → P.IsMaximal → (t : Zb) ∈ P → Ine P ≤ H) (w : Qb →* Qb)
    (hw : ∀ t : ℕ, t.Prime → t ∣ N → ∀ ζ, IsPrimitiveRoot ζ t → IsPrimitiveRoot (w ζ) t) :
    ∃ t ∈ H, ∀ z : Qb, z ^ N = 1 → t z = w z := by
  suffices key : ∀ s : Finset ℕ, s ⊆ N.primeFactors → ∃ t ∈ H, ∀ z : Qb, z ^ (∏ i ∈ s, i) = 1 → t z = w z by
    have := key N.primeFactors subset_rfl
    rwa [Nat.prod_primeFactors_of_squarefree sq] at this
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨1, one_mem _, fun z hz => ?_⟩
    have : z = 1 := by simpa using hz
    simp [this]
  | insert e s hes ih =>
    intro hs
    obtain ⟨t', ht', a'⟩ := ih ((Finset.subset_insert _ _).trans hs)
    have em := hs (Finset.mem_insert_self _ _)
    have ep : e.Prime := Nat.prime_of_mem_primeFactors em
    have eN : e ∣ N := Nat.dvd_of_mem_primeFactors em
    have sp : ∀ i ∈ s, i.Prime := fun i hi => Nat.prime_of_mem_primeFactors (hs (Finset.mem_insert_of_mem hi))
    have cop : e.Coprime (∏ i ∈ s, i) := Nat.Coprime.prod_right fun i hi =>
      (Nat.coprime_primes ep (sp i hi)).2 fun z => hes (z ▸ hi)
    have M0 : 0 < ∏ i ∈ s, i := Finset.prod_pos fun i hi => (sp i hi).pos
    obtain ⟨P, hP, eP⟩ := ex_max ep
    have : Fact e.Prime := ⟨ep⟩
    obtain ⟨ζ, hζ⟩ := SolubleExtensionTower.ex_prim ep
    have hζ' : IsPrimitiveRoot (t'⁻¹ (w ζ)) e := (hw e ep eN ζ hζ).map_of_injective
      (f := ((t'⁻¹ : G) : Qb →+* Qb)) (t'⁻¹ : G).injective
    obtain ⟨t₁, ht₁, a₁⟩ := TotallyRealModularity.FontaineLaffaille.c.exists_inertia_map_primitiveRoot_eq hP eP hζ hζ'
    have f1 : t₁ ∈ Gal (cyc (∏ i ∈ s, i)) := TotallyRealModularity.P.T.unram_cyc' M0 cop P hP eP ht₁
    refine ⟨t' * t₁, mul_mem ht' (hH e P ep eN hP eP ht₁), fun z hz => ?_⟩
    rw [Finset.prod_insert hes] at hz
    obtain ⟨x, y, hx, hy, rfl⟩ := exists_mul_rootsOfUnity_of_coprime cop (Nat.mul_pos ep.pos M0) hz
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
    have b1 : t₁ y = y := mem_Gal.1 f1 y (IntermediateField.subset_adjoin ℚ _ hy)
    have b2 : t' (t'⁻¹ (w ζ)) = w ζ := by
      rw [← AlgEquiv.mul_apply]
      simp
    rw [AlgEquiv.mul_apply, map_mul, map_mul, map_pow, map_pow, b1, a₁, b2, a' y hy, map_mul, map_pow]

theorem l0_ex (hFl : K.Fl) (hCyc : SplitCyclotomicTower) {F X : Fld} [NumberField F] (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) {B₀ : Finset (AutomorphicTensorProduct.Pl F)}
    (hQ : Q.Spl B₀) (hFX : F ≤ X) (gX : GalOver ⊥ X) {N n u : ℕ} (par : IsDworkParameterAnyRank N n u) (sq : Squarefree N)
    (uX : ∀ t : ℕ, t.Prime → t ∣ N → UnramIn t X)
    (he : ∀ (t : ℕ) (P : Ideal Zb) (hP : P.IsMaximal), t.Prime → t ∣ N → (t : Zb) ∈ P → (pt F P hP).v ∈ B₀)
    (h : ∀ g ∈ Gal F, ∃ (P : Ideal Zb) (hP : P.IsMaximal) (φ : G), (pt F P hP).v ∈ B₀ ∧
      IsFrob F P φ ∧ φ⁻¹ * g ∈ Gal X) :
    FieldTower₃ Q.k (Q.k ⊔ K0 N n u) ∧ Fd (Q.k ⊔ K0 N n u) ∧ LinearlyDisjointFromGalois F (Q.k ⊔ K0 N n u) X ∧
      LinearlyDisjointFromGalois F (Q.k ⊔ K0 N n u ⊔ cyc N : Fld) X ∧ ∃ t ∈ Gal (Q.k ⊔ K0 N n u : Fld), ∀ z : Qb, z ^ N = 1 → t z = z ^ u := by
  have fk := sq_fd hFl Q
  have tw0 : FieldTower₃ Q.k (Q.k ⊔ K0 N n u) := hCyc Q.k N n u fk par sq fun P hP NP => by
    by_contra ns
    refine not_mem_N sq hP (fun t tp td tP => ns (sq_spl hFl Q hQ hP (he t P hP tp td tP))) NP
  have hH : ∀ (t : ℕ) (P : Ideal Zb), t.Prime → t ∣ N → P.IsMaximal → (t : Zb) ∈ P →
      Ine P ≤ Gal Q.k ⊓ Gal X := fun t P tp td hP tP x hx =>
    ⟨sq_loc Q hQ hP (he t P hP tp td tP) (hf.mem_local_of_mem_inertia₂ hx (Gal_anti hFX (uX t tp td P hP tP hx))),
      uX t tp td P hP tP hx⟩
  have dC : LinearlyDisjointFromGalois F (Q.k ⊔ K0 N n u ⊔ cyc N : Fld) X := disj_tr (disj_sq Q hQ h) fun g hg => by
    obtain ⟨t, ⟨tk, tX⟩, a⟩ := exists_mem_agree_on_rootsOfUnity_of_inertia sq (Gal Q.k ⊓ Gal X) hH (MonoidHomClass.toMonoidHom g)
      (fun _ _ _ ζ hζ => hζ.map_of_injective (f := (g : Qb →+* Qb)) g.injective)
    have mc : t⁻¹ * g ∈ Gal (cyc N) := SolubleExtensionTower.mem_Gal_cyc fun z hz => by
      have a' : t z = g z := a z hz
      rw [AlgEquiv.mul_apply, ← a']
      exact t.symm_apply_apply z
    refine ⟨t⁻¹ * g, mem_Gal_sup.2 ⟨mem_Gal_sup.2 ⟨mul_mem (inv_mem tk) hg, Gal_anti (SolubleExtensionTower.K0_le_cyc N n u) mc⟩, mc⟩, ?_⟩
    have := gX.2 g⁻¹ (Gal_bot _) t tX
    simpa using this
  refine ⟨tw0, fd_top tw0 fk, fun g hg => ?_, dC, ?_⟩
  · obtain ⟨h, hh, m⟩ := dC g hg
    exact ⟨h, (mem_Gal_sup.1 hh).1, m⟩
  · have cu : u.Coprime N := (ZMod.isUnit_iff_coprime u N).1 (IsUnit.of_pow_eq_one
      (par.ord ▸ pow_orderOf_eq_one (u : ZMod N)) par.np.ne_zero)
    obtain ⟨t, ⟨tk, tX⟩, a⟩ := exists_mem_agree_on_rootsOfUnity_of_inertia sq (Gal Q.k ⊓ Gal X) hH (powMonoidHom u)
      (fun t _ td ζ hζ => hζ.pow_of_coprime u (Nat.Coprime.coprime_dvd_right td cu))
    have a' : ∀ z : Qb, z ^ N = 1 → t z = z ^ u := a
    exact ⟨t, mem_Gal_sup.2 ⟨tk, DworkFamily.DworkMonodromyAllRanks.TraceIdentityAnyRank.tau_K0 par a'⟩, a'⟩

end DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
open PolarisedDeformation DworkFamily DworkFamily.InitialDataFieldChoice DworkFamily.F.ChoiceOfFields DworkFamily.PolarisedTypeConjugation DworkFamily.Q.InitialDataTwoPrimeModulus

lemma q_perm {e n u : ℕ} [Fact e.Prime] (hu : orderOf (u : ZMod e) = n) {q : ℕ} (hq : orderOf (q : ZMod e) = n) :
    ∃ τ : Equiv.Perm (Fin n), ∀ j : Fin n, (u : ZMod e) ^ (τ j).val = (q : ZMod e) ^ j.val := by
  have := SolubleExtensionTower.range_pow_eq hq hu
  rw [map_range_fin, map_range_fin] at this
  obtain ⟨e, he⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ex_equiv _ _ this
  exact ⟨e, he⟩

lemma seed_place (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) {L₀ : Fld} (fL : Fd L₀) {e n u : ℕ} (hu : orderOf (u : ZMod e) = n) (ep : e.Prime)
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u) (B : Finset ℕ) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧ (e : Zb) ∉ P ∧ Spl L₀ P ∧ orderOf (GaloisComparison.qq L₀ P : ZMod e) = n := by
  have cm := fL.1
  have fdk : FiniteDimensional ℚ (kp L₀) := cm.tr.1
  have fL₀ : FiniteDimensional ℚ L₀ := cm.fd
  have nk : NumberField (kp L₀) := { to_charZero := inferInstance, to_finiteDimensional := fdk }
  have nL : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := fL₀ }
  have fc : FiniteDimensional ℚ (cyc e) := AutomorphyLiftingStatement.fd_cyc ep.pos
  have fN : FiniteDimensional ℚ (L₀ ⊔ cyc e : Fld) := AutomorphyLiftingStatement.fd_sup fL₀ fc
  obtain ⟨P, hP, oB, -, iP, φ, hφ, m⟩ := hCh (kp L₀) (L₀ ⊔ cyc e) (cm.le.trans le_sup_left) fN t (Gal_anti cm.le ht)
    (insert e B)
  have := hP
  have eP : (e : Zb) ∉ P := oB e (Finset.mem_insert_self _ _) ep
  obtain ⟨m1, m2⟩ := mem_Gal_sup.1 m
  have φL : φ ∈ Gal L₀ := by simpa using mul_mem ht (inv_mem m1)
  have spl : Spl L₀ P := fun g hg => by
    obtain ⟨j, i, hi, n', hn, rfl⟩ := CharactersWithLocalConditions.cyc L₀ cm.le hφ hg.2 hg.1
    exact mul_mem (mul_mem (pow_mem φL j) (Gal_anti le_sup_left (iP hi.1))) hn
  refine ⟨P, hP, fun x hx => oB x (Finset.mem_insert_of_mem hx), eP, spl, ?_⟩
  obtain ⟨ζ, hζ⟩ := SolubleExtensionTower.ex_prim ep
  have hq : GaloisComparison.qq L₀ P = GaloisComparison.qq (kp L₀) P := mh1.residueCard_eq_of_split₂ cm.le hP spl
  have a1 := frob_root hφ eP hζ.pow_eq_one
  have a2 : (φ⁻¹ * t) ζ = ζ := mem_Gal.1 m2 ζ (IntermediateField.subset_adjoin ℚ _ hζ.pow_eq_one)
  have a3 : t ζ = φ ζ := by
    have : t ζ = (φ * (φ⁻¹ * t)) ζ := by simp
    rw [this, AlgEquiv.mul_apply, a2]
  rw [h1 ζ hζ.pow_eq_one, a1] at a3
  have a4 : ζ ^ (u % e) = ζ ^ (GaloisComparison.qq (kp L₀) P % e) := by
    rw [← pow_eq_pow_mod _ hζ.pow_eq_one, ← pow_eq_pow_mod _ hζ.pow_eq_one]
    exact a3
  have a5 := hζ.pow_inj (Nat.mod_lt _ ep.pos) (Nat.mod_lt _ ep.pos) a4
  have a6 : (u : ZMod e) = (GaloisComparison.qq (kp L₀) P : ZMod e) := (ZMod.natCast_eq_natCast_iff' _ _ _).2 a5
  rw [hq, ← a6]
  exact hu

theorem inertial_type_fermat_fibre {N n u l e : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} {P : Ideal Zb} {L : Fld}
    (he : e.Prime) (heN : e ∣ N) (N0 : 0 < N) (hu : orderOf (u : ZMod e) = n) (F : Fam N n u l j J) (ι : Ql l ≃+* ℂ)
    (fd : FiniteDimensional ℚ L) (hK : K0 N n u ≤ L) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hNP : (N : Zb) ∉ P)
    (lN : e ≠ l) (jb : PrimeOrderBound n < e) {c c' γ : Qb} (cL : c ∈ L) (c0 : c ≠ 0) (cL' : c' ∈ L) (c0' : c' ≠ 0)
    (hγ : γ ^ N = c) (hγ' : γ ^ e = c')
    (cop : e.Coprime (GaloisComparison.qq L P)) (ord : orderOf ((GaloisComparison.qq L P : ℕ) : ZMod e) = n)
    (hs : ∃ s ∈ Ine P ⊓ Gal L, rho γ s ≠ 1) : TyG ι L P (F.R c 0) e := by
  have : Fact e.Prime := ⟨he⟩
  have : NeZero e := ⟨he.ne_zero⟩
  have : NeZero N := ⟨N0.ne'⟩
  obtain ⟨e₀, eu, hz⟩ := F.v0z
  obtain ⟨X, hX⟩ := fam_diag F fd hK N0 cL c0 hγ
  set q := GaloisComparison.qq L P with hq
  set e₁ : ZMod e := ZMod.castHom heN (ZMod e) e₀ with he₁
  have e1u : IsUnit e₁ := eu.map (ZMod.castHom heN (ZMod e))
  have fixc : ∀ x ∈ Ine P ⊓ Gal L, x c = c := fun x hx => mem_Gal.1 hx.2 _ cL
  have fixc' : ∀ x ∈ Ine P ⊓ Gal L, x c' = c' := fun x hx => mem_Gal.1 hx.2 _ cL'
  have ne : ∀ x, ι (j (rho γ x)) ≠ 0 := fun x e => rho_ne N0 hγ c0 (x := x)
    (j.injective (ι.injective (by simpa using e)))
  let θ : G → ℂˣ := fun x => Units.mk0 (ι (j (rho γ x))) (ne x)
  have θv : ∀ x, ((θ x : ℂˣ) : ℂ) = ι (j (rho γ x)) := fun x => rfl
  have θN : ∀ x ∈ Ine P ⊓ Gal L, θ x ^ e = 1 := fun x hx => Units.ext (by
    rw [Units.val_pow_eq_pow_val, θv, ← map_pow, ← map_pow, rho_pow he.pos hγ' c0' (fixc' x hx)]; simp)
  have θm : IsHom (Ine P ⊓ Gal L) θ := fun a ha b hb => Units.ext (by
    rw [Units.val_mul, θv, θv, θv, rho_mul N0 hγ c0 hP hNP ha.1 (fixc a ha) (fixc b hb)]; simp)
  let ϑ : G → ℂˣ := fun x => θ x ^ e₁.val
  have e0 : e₁.val.Coprime e := by
    have h1 : e₁ ≠ 0 := e1u.ne_zero
    have h2 : e₁.val ≠ 0 := fun h => h1 ((ZMod.val_eq_zero e₁).1 h)
    exact ((Nat.Prime.coprime_iff_not_dvd he).2 fun d =>
      h2 (Nat.eq_zero_of_dvd_of_lt d (ZMod.val_lt e₁))).symm
  obtain ⟨s, hs, s1⟩ := hs
  have tm : Tm L P e ϑ := by
    refine ⟨fun a ha b hb => ?_, ⟨IntermediateField.adjoin ℚ {γ}, fd_adjoin γ, fun g hg hg' => ?_⟩,
      fun g hg => ?_, s, hs, ?_⟩
    · show θ (a * b) ^ e₁.val = θ a ^ e₁.val * θ b ^ e₁.val
      rw [θm a ha b hb, mul_pow]
    · have : rho γ g = 1 := by
        rw [rho, mem_Gal_adjoin.1 hg', div_self (gam_ne N0 hγ c0)]
      show θ g ^ e₁.val = 1
      have t1 : θ g = 1 := Units.ext (by rw [θv, this]; simp)
      rw [t1, one_pow]
    · show (θ g ^ e₁.val) ^ e = 1
      rw [pow_right_comm, θN g hg, one_pow]
    · apply orderOf_eq_prime
      · show (θ s ^ e₁.val) ^ e = 1
        rw [pow_right_comm, θN s hs, one_pow]
      · intro h
        have := (pow_eq_one_iff_of_coprime e0).1 ⟨h, θN s hs⟩
        exact s1 (j.injective (ι.injective (by
          have e2 := congrArg Units.val this
          rw [θv] at e2
          simpa using e2)))
  obtain ⟨τ, hτ⟩ := q_perm hu ord
  have hb : ∀ x ∈ ((Ine P ⊓ Gal L : Subgroup G) : Set G), ((gn X)⁻¹ * gen (F.R c 0) x * ((gn X)⁻¹)⁻¹).val =
      Matrix.diagonal fun i : Fin n => j (rho γ x) ^ (e₀ * (u : ZMod N) ^ i.val).val := fun x hx => by
    have e1 : gen (F.R c 0) x = gn X * gn (F.V0 1 (rho γ x)) * (gn X)⁻¹ := by
      rw [gen, hX P hP hl hNP x hx, map_mul, map_mul, map_inv]
    rw [e1, inv_inv, show (gn X)⁻¹ * (gn X * gn (F.V0 1 (rho γ x)) * (gn X)⁻¹) * gn X =
      gn (F.V0 1 (rho γ x)) by group]
    exact hz _ (rho_pow N0 hγ c0 (fixc x hx))
  obtain ⟨Y, hY⟩ := perm_form τ hb
  refine ⟨he, jb, lN, hP, hl, ϑ, tm, cop, ord, fun i g => ((ϑ g ^ q ^ i.val : ℂˣ) : ℂ), Y,
    (map_range_fin n (fun k g => ((ϑ g ^ q ^ k : ℂˣ) : ℂ))).symm, fun x hx => ?_⟩
  rw [hY x hx, Matrix.diagonal_map (map_zero ι)]
  congr 1
  ext i
  have w1 : (ι (j (rho γ x))) ^ e = 1 := by
    rw [← map_pow, ← map_pow, rho_pow he.pos hγ' c0' (fixc' x hx)]; simp
  rw [map_pow]
  show _ = (((θ x ^ e₁.val) ^ q ^ i.val : ℂˣ) : ℂ)
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, θv]
  have w2 : (ι (j (rho γ x)) ^ e₁.val) ^ e = 1 := by rw [pow_right_comm, w1, one_pow]
  have e3 := pow_val_mul w1 e₁ (((q ^ i.val : ℕ) : ZMod e))
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ w2] at e3
  rw [e3]
  rw [pow_cast heN w1, map_mul, map_pow, map_natCast, hτ, ← he₁]
  push_cast
  rfl

theorem fermat_fibre_conj_diagonal {N u l n e : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j} (F : Fam N n u l j J) {k : Fld} {c : Qb}
    {P : Ideal Zb} (par : IsDworkParameterAnyRank N n u) (he : e.Prime) (heN : e ∣ N) (fk : FiniteDimensional ℚ k) (k0 : K0 N n u ≤ k)
    (ck : c ∈ k) (c0 : c ≠ 0) [P.IsPrime] (eP : (e : Zb) ∉ P) {φ : G} (hφ : IsFrob k P φ)
    (od : orderOf (GaloisComparison.qq k P : ZMod e) = n) :
    ∃ W : Rep n (Ol l), Iso (Gal k) W (F.R c 0) ∧ ∀ g ∈ Gal k ⊓ Gal (cyc N), ∀ a b, a ≠ b → (W g).val a b = 0 := by
  have N0 : 0 < N := by have := par.three; omega
  have : NeZero e := ⟨he.ne_zero⟩
  obtain ⟨θ, b, e', -, -, -, -, ind⟩ := F.fer k c fk k0 ck c0
  have hb : ActsOnRootsOfUnityByPow e φ (GaloisComparison.qq k P : ZMod e) := fun z hz => by
    rw [DworkFamily.FrobeniusMonomialShape.frob_root eP hφ hz, ZMod.val_natCast, ← pow_eq_pow_mod _ hz]
  obtain ⟨σ, hσ⟩ := DworkFamily.FontaineMazurAllRanks.DworkCyclotomicAction.ex_sig par k0 he heN hφ.1 hb od
  obtain ⟨W, I, iso⟩ := ind σ hσ
  exact ⟨W, iso, fun g hg a b' h => FrobeniusMonomialShape.diag_cyc Gal_sup_le_right
    (fun i j m => DworkFamily.Q.GaussPeriodGaloisAction.sig_inj N0 par.ord (fun i => (hσ i).2) m) I hg.1 hg.2 a b' h⟩

theorem seed_ex (hCh : TotallyRealModularity.ChebotarevDegreeOne₂) {L₀ : Fld} (fL : Fd L₀) {N e n u : ℕ} (hu : orderOf (u : ZMod e) = n) (nn : IsPrimeDivisorOfSquarefree N e)
    {t : G} (ht : t ∈ Gal L₀) (h1 : ∀ z : Qb, z ^ e = 1 → t z = z ^ u) [NumberField (kp L₀)] :
    ∃ (P₁ P₂ : Ideal Zb) (c : 𝓞 (kp L₀)), c ≠ 0 ∧ (∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, P.IsMaximal) ∧
      (∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, Spl L₀ P) ∧ (∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, (N : Zb) ∉ P) ∧
      (∃ B : Finset ℕ, ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, ¬ Off B P) ∧
      (∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, orderOf (GaloisComparison.qq L₀ P : ZMod e) = n) ∧ Two (ConjugatePlacesOfPair L₀ P₁ P₂) ∅ ∧
      ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, ∀ γ : Qb, γ ^ e = ((c : kp L₀) : Qb) → ∃ s ∈ Ine P ⊓ Gal L₀, PolarisedTypeConjugation.rho γ s ≠ 1 := by
  have cm := fL.1
  have fL₀ : FiniteDimensional ℚ L₀ := cm.fd
  have nL : NumberField L₀ := { to_charZero := inferInstance, to_finiteDimensional := fL₀ }
  have ep := nn.ep
  obtain ⟨P₁, m₁, o₁', e₁, s₁, o₁⟩ := seed_place hCh fL hu ep ht h1 N.primeFactors
  have := m₁
  have f₁ : ∀ t : ℕ, t.Prime → t ∣ N → (t : Zb) ∉ P₁ := fun t tp td =>
    o₁' t (Nat.mem_primeFactors.2 ⟨tp, td, nn.sq.ne_zero⟩) tp
  obtain ⟨t₁, tp₁, tP₁⟩ := exists_prime_under P₁
  obtain ⟨P₂, m₂, oB, e₂, s₂, o₂⟩ := seed_place hCh fL hu ep ht h1 (insert t₁ N.primeFactors)
  have := m₂
  have f₂ : ∀ t : ℕ, t.Prime → t ∣ N → (t : Zb) ∉ P₂ := fun t tp td =>
    oB t (Finset.mem_insert_of_mem (Nat.mem_primeFactors.2 ⟨tp, td, nn.sq.ne_zero⟩)) tp
  obtain ⟨t₂, tp₂, tP₂⟩ := exists_prime_under P₂
  have n₂ : (t₁ : Zb) ∉ P₂ := oB t₁ (by simp) tp₁
  have hm : ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, P.IsMaximal := by
    rintro P ⟨g, -, rfl | rfl⟩
    · exact smul_max m₁ g
    · exact smul_max m₂ g
  obtain ⟨c, c0, hc⟩ := PolarisedTypeConjugation.ex_pow (k := kp L₀) ({P₁, P₂} : Finset (Ideal Zb)) (by
    intro P hP
    rcases Finset.mem_insert.1 hP with rfl | h
    · exact m₁
    · rw [Finset.mem_singleton.1 h]; exact m₂) (by
    have key : P₁.under (𝓞 (kp L₀)) ≠ P₂.under (𝓞 (kp L₀)) := fun z => n₂ (by
      have : ((t₁ : ℕ) : 𝓞 (kp L₀)) ∈ P₁.under (𝓞 (kp L₀)) := by
        show algebraMap (𝓞 (kp L₀)) Zb _ ∈ P₁
        rw [map_natCast]
        exact tP₁
      rw [z] at this
      have e' : algebraMap (𝓞 (kp L₀)) Zb ((t₁ : ℕ) : 𝓞 (kp L₀)) ∈ P₂ := this
      rwa [map_natCast] at e')
    intro P hP P' hP' z
    rcases Finset.mem_insert.1 hP with rfl | h <;> rcases Finset.mem_insert.1 hP' with rfl | h'
    · rfl
    · rw [Finset.mem_singleton.1 h'] at z ⊢
      exact absurd z key
    · rw [Finset.mem_singleton.1 h] at z ⊢
      exact absurd z.symm key
    · rw [Finset.mem_singleton.1 h, Finset.mem_singleton.1 h']) (fun _ => 1)
  have hDq : ∀ {g : G} {P : Ideal Zb} [P.IsMaximal], g ∈ Gal (kp L₀) → GaloisComparison.qq L₀ (g • P) = GaloisComparison.qq L₀ P := fun hg =>
    residueCard_smul_eq (fun x hx => kb.conj_mem_gal_of_fd fL hg hx) fun x hx => by simpa using kb.conj_mem_gal_of_fd fL (inv_mem hg) hx
  have hDe : ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, (e : Zb) ∉ P := by
    rintro P ⟨g, -, rfl | rfl⟩
    · exact fun z => e₁ (nat_mem.1 z)
    · exact fun z => e₂ (nat_mem.1 z)
  have hD3 : ∀ P ∈ ConjugatePlacesOfPair L₀ P₁ P₂, ∀ t : ℕ, t.Prime → t ∣ N → (t : Zb) ∉ P := by
    rintro P ⟨g, -, rfl | rfl⟩ t tp td
    · exact fun z => f₁ t tp td (nat_mem.1 z)
    · exact fun z => f₂ t tp td (nat_mem.1 z)
  refine ⟨P₁, P₂, c, c0, hm, ?_, fun P hP => not_mem_N nn.sq (hm P hP) (hD3 P hP), ⟨{t₁, t₂}, ?_⟩, ?_,
    ⟨P₁, left_mem_Dset, P₂, right_mem_Dset, ?_, by simp, by simp⟩, ?_⟩
  · rintro P ⟨g, hg, rfl | rfl⟩
    · exact kb.split_smul_of_mem_gal_maximalReal fL hg s₁
    · exact kb.split_smul_of_mem_gal_maximalReal fL hg s₂
  · rintro P ⟨g, -, rfl | rfl⟩ o
    · exact o t₁ (by simp) tp₁ (nat_mem.2 tP₁)
    · exact o t₂ (by simp) tp₂ (nat_mem.2 tP₂)
  · rintro P ⟨g, hg, rfl | rfl⟩
    · rw [hDq hg]; exact o₁
    · rw [hDq hg]; exact o₂
  · intro s sp sP sP'
    have : s = t₁ := CharactersWithLocalConditions.prime_unique m₁.ne_top sp tp₁ sP tP₁
    exact n₂ (this ▸ sP')
  · rintro P ⟨g, hg, rfl | rfl⟩ γ hγ
    · have u1 := BaseChangeAndInduction.Q.under_smul (k := kp L₀) hg P₁
      obtain ⟨a, b⟩ := hc P₁ (by simp)
      exact exists_inertia_kummer_ne_one fL (smul_max m₁ g) c c0 (by rw [u1]; exact a) (by rw [u1]; exact b) ep (hDe _ ⟨g, hg, Or.inl rfl⟩) hγ
    · have u1 := BaseChangeAndInduction.Q.under_smul (k := kp L₀) hg P₂
      obtain ⟨a, b⟩ := hc P₂ (by simp)
      exact exists_inertia_kummer_ne_one fL (smul_max m₂ g) c c0 (by rw [u1]; exact a) (by rw [u1]; exact b) ep (hDe _ ⟨g, hg, Or.inr rfl⟩) hγ

end DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.FontaineMazurAllRanks DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ClearedFamilyPolarisation DworkFamily.F.ChoiceOfFields DworkFamily.Q.InitialDataTwoPrimeModulus DworkFamily.X.RegularWeightInitialReduction
set_option backward.isDefEq.respectTransparency false

lemma IsPrimeDivisorOfSquarefree.e_of {N e : ℕ} (h : IsPrimeDivisorOfSquarefree N e) {P : Ideal Zb} (a : (N : Zb) ∉ P) : (e : Zb) ∉ P := fun m => a (by
  rw [h.Neq, Nat.cast_mul]
  exact P.mul_mem_right _ m)

structure BaseFieldData (N e n u p l : ℕ) [Fact p.Prime] [Fact l.Prime] (jp : Qb →+* Ql p) (jl : Qb →+* Ql l)
    (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (Jp : Jac p jp) (Jl : Jac l jl)
    (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) (L₀ : Fld) (c : Qb) (c₁ : Zb)
    (ψp : G → (Ol p)ˣ) (ψl : G → (Ol l)ˣ) (D₀ : Set (Ideal Zb)) (Bc : Finset ℕ) : Prop where
  par : IsDworkParameterAnyRank N n u
  nn : IsPrimeDivisorOfSquarefree N e
  comp : ∀ x : Qb, ιl (jl x) = ιp (jp x)
  fd : Fd L₀
  k0 : K0 N n u ≤ L₀
  c0 : c ≠ 0
  const_mem_plusField : c ∈ kp L₀
  cz : (c₁ : Qb) = c
  cu : ∀ P : Ideal Zb, P.IsMaximal → Off Bc P → UnitAt P c
  cl : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnitAt P c
  ψrp : IsRep (Gal L₀) (c1 ψp)
  ψrl : IsRep (Gal L₀) (c1 ψl)
  ψcd : ∀ s ∈ Gal (kp L₀), s ∉ Gal L₀ → ∀ g ∈ Gal L₀,
    eps l g ^ (N - n - 1) * (((ψl g : Ol l) : Ql l) * ((ψl (s * g * s⁻¹) : Ol l) : Ql l)) = 1
  psiConjugateDual : ∀ s ∈ Gal (kp L₀), s ∉ Gal L₀ → ∀ g ∈ Gal L₀,
    eps p g ^ (N - n - 1) * (((ψp g : Ol p) : Ql p) * ((ψp (s * g * s⁻¹) : Ol p) : Ql p)) = 1
  ψcmp : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → (p : Zb) ∉ P → (l : Zb) ∉ P →
    Unram L₀ P (c1 ψp) ∧ Unram L₀ P (c1 ψl) ∧ ∀ φ, IsFrob L₀ P φ →
      ιp ((ψp φ⁻¹ : Ol p) : Ql p) = ιl ((ψl φ⁻¹ : Ol l) : Ql l)
  ψl1 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris 1 l L₀ P (c1 ψl)
  wtW : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
    PadicHodge.D.dR n l L₀ P (TensorProductLifting.tw (Fl.R c 0) fun g => (ψl g)⁻¹) (eta l n)
  pl : p ≠ l
  pn : p ≠ n
  lN : ¬ l ∣ N
  l1N : l ≡ 1 [MOD N]
  pN : ¬ p ∣ N
  lsplit : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal L₀
  dv0 : IsSplitPlaceSetAwayFromEll l L₀ D₀
  two0 : Two D₀ ∅
  tyW : ∀ P ∈ D₀, TyG ιl L₀ P (Fl.R c 0) e
  ψD : ∀ P ∈ D₀, Unram L₀ P (c1 ψl)
  od : ∀ P ∈ D₀, orderOf (GaloisComparison.qq L₀ P : ZMod e) = n
  eD : ∀ P ∈ D₀, (N : Zb) ∉ P
  el : e ≠ l

variable {N e n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {L₀ : Fld} {c : Qb} {c₁ : Zb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)} {Bc : Finset ℕ}

end DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.FontaineMazurAllRanks DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ClearedFamilyPolarisation DworkFamily.F.ChoiceOfFields DworkFamily.Q.InitialDataTwoPrimeModulus
set_option backward.isDefEq.respectTransparency false

lemma cyc_le {t N : ℕ} (d : t ∣ N) : cyc t ≤ cyc N :=
  IntermediateField.adjoin.mono _ _ _ fun z hz => by
    obtain ⟨m, rfl⟩ := d
    have h : z ^ t = 1 := hz
    show z ^ (t * m) = 1
    rw [pow_mul, h, one_pow]

lemma mod_N {l N : ℕ} (lp : l.Prime) (sq : Squarefree N) (lN : N < l)
    (h : ∀ {t : ℕ}, t ∣ N → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal (cyc t)) : l ≡ 1 [MOD N] := by
  have dv : N ∣ l - 1 := by
    rw [← Nat.prod_primeFactors_of_squarefree sq]
    refine Finset.prod_primes_dvd _ (fun t ht => (Nat.prime_of_mem_primeFactors ht).prime) fun t ht => ?_
    have tp := Nat.prime_of_mem_primeFactors ht
    have td := Nat.dvd_of_mem_primeFactors ht
    have tl : t ≤ N := Nat.le_of_dvd (Nat.pos_of_ne_zero sq.ne_zero) td
    exact (Nat.modEq_iff_dvd' lp.one_lt.le).1 (split_mod lp tp (by omega) (h td)).symm
  exact ((Nat.modEq_iff_dvd' lp.one_lt.le).2 dv).symm

end DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.FontaineMazurAllRanks DworkFamily.InitialDataFieldChoice DworkFamily.GaloisDataAscent DworkFamily.ClearedFamilyPolarisation DworkFamily.F.ChoiceOfFields DworkFamily.Q DworkFamily.Q.InitialDataTwoPrimeModulus DworkFamily.X.RegularWeightInitialReduction
set_option backward.isDefEq.respectTransparency false

variable {N e n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
  {ιp : Ql p ≃+* ℂ} {ιl : Ql l ≃+* ℂ} {Jp : Jac p jp} {Jl : Jac l jl}
  {Fp : Fam N n u p jp Jp} {Fl : Fam N n u l jl Jl} {L₀ L : Fld} {c : Qb}
  {ψp : G → (Ol p)ˣ} {ψl : G → (Ol l)ˣ} {D₀ : Set (Ideal Zb)}

lemma step_cyc {A B X Z : Fld} (d : LinearlyDisjointFromGalois A B X) (cX : Z ≤ X) {g : G} (hg : g ∈ Gal A) (gc : g ∈ Gal Z) :
    ∃ h ∈ Gal B, h ∈ Gal Z ∧ h⁻¹ * g ∈ Gal X := by
  obtain ⟨h, hh, m⟩ := d g hg
  refine ⟨h, hh, ?_, m⟩
  have := mul_mem gc (inv_mem (Gal_anti cX m))
  simpa using this

end DworkFamily.FontaineMazurAllRanks.SquarefreeLevelPrimeData
end
end
