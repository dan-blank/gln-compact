import GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.Frobenius
import GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.DirichletCharacters

noncomputable section
namespace SteinbergForms.Hasse
open NumberField
open GaussianFoundations.Ideles hiding ord
open scoped IsMulCommutative ComplexConjugate
set_option linter.unusedSectionVars false

variable {F E C : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [CommGroup C] [Finite C] [IsCyclic C] {p q n ℓ A : ℕ} {ζ x : E}

theorem val_autToPow [NeZero q] (h : IsPrimitiveRoot ζ q) {g : Gal(E/F)} {a : ℤ} (k : g ζ = ζ ^ a) : (h.autToPow F g).1 = a := by
  have z := h.ne_zero (NeZero.ne q)
  have := (h.zpow_eq_one_iff_dvd (a - (h.autToPow F g).1.val)).1 (by rw [zpow_sub₀ z, zpow_natCast, h.autToPow_spec F, k, div_self (zpow_ne_zero _ z)])
  simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub ..).2 this

theorem autToPow_eq [NeZero q] (h : IsPrimitiveRoot ζ q) {g : Gal(E/F)} {a : ℤ} {u : (ZMod q)ˣ} (e : u.1 = a) (k : g ζ = ζ ^ a) : h.autToPow F g = u :=
  Units.ext ((val_autToPow h k).trans e.symm)

def HasValues (q : ℕ) (P : Finset ℕ) (c : ℕ → C) : Prop := q ≠ 0 ∧ (∀ p ∈ P, p.Coprime q) ∧
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {ζ : E}, IsPrimitiveRoot ζ q →
    ∃ θ : Gal(E/F) →* C, ∀ p ∈ P, ∀ g : Gal(E/F), IsFrobenius p g → θ g = c p

theorem exists_hasValues (h : IsPrimitiveRoot ζ (Nat.card C)) {P : Finset ℕ} (prime : ∀ p ∈ P, p.Prime) (c : ℕ → C)
    (k : ∀ (A : ℕ) (x : E), x ^ Nat.card C = A → ∀ p ∈ P, c p ^ A.factorization p = 1) : ∃ q, HasValues q P c := by
  obtain ⟨q, z, η, h⟩ := exists_character h (a := fun p : P => p) (fun p => by simpa using (prime _ p.2).ne_zero) (c ·) fun e x r =>
    Finset.prod_eq_one fun p _ => by
      have := k (∏ p : P, p ^ e p) x (by simpa using r) p p.2
      rw [Nat.factorization_prod_apply fun p _ => pow_ne_zero _ (prime _ p.2).ne_zero] at this
      simpa [fun p : P => (prime _ p.2).factorization, Finsupp.single_apply] using this
  have := NeZero.mk z
  have cop (p) (m : p ∈ P) : p.Coprime q := have ⟨u, e, _⟩ := h ⟨p, m⟩; (ZMod.isUnit_iff_coprime ..).1 ⟨u, by simpa using e⟩
  refine ⟨q, z, cop, fun F E _ _ _ _ _ ζ r => ⟨η.comp (r.autToPow F), fun p m g f => ?_⟩⟩
  have := Fact.mk (prime p m)
  obtain ⟨u, e, k⟩ := h ⟨p, m⟩
  exact (congrArg η (autToPow_eq r e (by simpa using f.root (cop p m) r.pow_eq_one))).trans k

theorem noInertia_rat : NoInertia ℚ p := fun _ _ _ _ _ => AlgEquiv.ext fun x => eq_ratCast _ x

theorem IsFrobenius.dvd_factorization [prime : Fact p.Prime] {σ : Gal(E/F)} (h : IsFrobenius p σ) (e : x ^ n = A) : n ∣ A.factorization p := by
  obtain rfl | z := eq_or_ne A 0
  · simp
  obtain ⟨v, m⟩ := exists_over E p
  have val {a k : ℕ} (z : a ≠ 0) (m : (a : 𝓞 E) ∈ v.asIdeal ^ k) (n : (a : 𝓞 E) ∉ v.asIdeal ^ (k + 1)) : ord v a = k :=
    (ord_int (a := a) (by simpa)).trans (congrArg _ (multiplicity_eq_of_dvd_of_not_dvd (Ideal.dvd_span_singleton.2 m) (mt Ideal.dvd_span_singleton.1 n)))
  have c := (Nat.ordCompl_pos p z).ne'
  rw [← Nat.ordProj_mul_ordCompl_eq_self A p, Nat.cast_mul] at e
  replace e := congrArg (ord v) e
  rw [ord_mul (by simp [prime.1.ne_zero]) (Nat.cast_ne_zero.2 c), Nat.cast_pow, ord_pow, ord_pow, val (k := 1) prime.1.ne_zero (by simpa) (h.notMem_sq _),
    val (k := 0) c (by simp) (by simpa using notMem_of_coprime (Nat.coprime_ordCompl prime.1 z) m)] at e
  exact Int.natCast_dvd_natCast.1 ⟨_, by simpa using e.symm⟩

theorem InertField.exists_split [prime : Fact ℓ.Prime] (I : InertField F ℓ n) : ∃ N, ∀ T : Finset (Place F), (∀ v ∈ T, (pnorm v).Prime ∧ N < pnorm v) →
    ∃ J : InertField F ℓ n, ∀ v ∈ T, IsFrobenius (pnorm v) (1 : Gal(J.M/J.M)) := by
  have g := I.generates
  have := g.isGalois; have := g.isCyclic; have := NeZero.of_pos g.pos
  obtain ⟨N, un⟩ := exists_noInertia I.M
  refine ⟨N + n + ℓ, fun T h => ?_⟩
  have (p) (m : p ∈ T.image pnorm) : p.Prime ∧ N + n + ℓ < p ∧ ∃ σ : Gal(I.M/F), IsFrobenius p σ := by
    obtain ⟨v, k, rfl⟩ := Finset.mem_image.1 m
    obtain ⟨p, l⟩ := h v k
    have := Fact.mk p
    exact ⟨p, l, (un _ (by omega) p).exists_isFrobenius rfl⟩
  choose! pr l σ fr using this
  obtain ⟨E, _, _, _, ζ, _, r, no⟩ := exists_cyclotomic ℚ n
  obtain ⟨q, z, cop, val⟩ := exists_hasValues (g.card ▸ r) (P := insert ℓ (T.image pnorm)) ((Finset.forall_mem_insert ..).2 ⟨prime.1, pr⟩)
      (fun p => if p = ℓ then 1 else (σ p)⁻¹) fun A x e p m => by
    split_ifs with ne
    · simp
    replace m := (Finset.mem_insert.1 m).resolve_left ne
    have := Fact.mk (pr p m)
    obtain ⟨τ, f⟩ := (no p (Nat.coprime_of_lt_prime g.pos.ne' (by have := l p m; omega) this.1) noInertia_rat).exists_isFrobenius exists_rat.choose_spec
    exact orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_natCard _).trans (f.dvd_factorization e))
  have := NeZero.mk z
  obtain ⟨E, _, _, _, ζ, _, r, no⟩ := exists_cyclotomic I.M q
  let : Algebra F E := .compHom E (algebraMap F I.M)
  have : IsScalarTower F I.M E := .of_algebraMap_eq' rfl
  obtain ⟨η, val⟩ := val F E r
  let ρ : Gal(E/F) →* Gal(I.M/F) := AlgEquiv.restrictNormalHom I.M
  have lift {p} [Fact p.Prime] (m) {v : Place F} (e : pnorm v = p) {σ : Gal(I.M/F)} (f : IsFrobenius p σ) : ∃ g : Gal(E/F), IsFrobenius p g ∧ ρ g = σ :=
    ((no p (cop p m) f.noInertia).exists_isFrobenius e).imp fun g k => ⟨k, (k.comap (algebraMap I.M E) fun x => (g.restrictNormal_commutes I.M x).symm).unique f⟩
  obtain ⟨v, m⟩ := exists_over F ℓ
  obtain ⟨φ, f, e⟩ := lift (p := ℓ) (Finset.mem_insert_self ..) (I.isFrobenius.pnorm_eq m) I.isFrobenius
  replace e : (ρ * η) φ = I.frob := by simp [e, val ℓ (by simp) φ f]
  obtain ⟨J, k⟩ := exists_inertField (ρ * η) f (e ▸ g.2) fun _ => e ▸ g.mem _
  refine ⟨J, fun v m => ?_⟩
  replace m := Finset.mem_image_of_mem pnorm m
  have := Fact.mk (pr _ m)
  obtain ⟨φ, f, e⟩ := lift (Finset.mem_insert_of_mem m) rfl (fr _ m)
  exact k _ φ f (by simp [e, val _ (Finset.mem_insert_of_mem m) φ f, show pnorm v ≠ ℓ by have := l _ m; omega])

variable [IsAbelianGalois ℚ E]

variable (E) in
theorem exists_conj : ∃ (φ : E →+* ℂ) (c : Gal(E/ℚ)), ∀ x, φ (c x) = conj (φ x) := by
  obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
  obtain ⟨c, e⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) φ (ComplexEmbedding.conjugate φ) (Subsingleton.elim ..)
  exact ⟨φ, c.symm, fun x => congr($e x)⟩

end SteinbergForms.Hasse
