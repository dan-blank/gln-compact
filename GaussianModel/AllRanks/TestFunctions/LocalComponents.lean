import GaussianModel.AllRanks.TestFunctions.Adeles

noncomputable section

namespace Grand.𝔸

open NumberField Filter Topology Set Rat.HeightOneSpectrum

variable (p : ℕ) [Fact p.Prime] {ℓ : ℕ} [Fact ℓ.Prime] {y z : 𝔸f} {q : ℚ}

scoped instance primes_fact (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

def place : GaussianFoundations.Ideles.Place ℚ := (primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩

theorem place_surjective (v : GaussianFoundations.Ideles.Place ℚ) : ∃ p : Nat.Primes, place p = v := ⟨primesEquiv v, primesEquiv.symm_apply_apply v⟩

theorem exists_local : ∃ e : (place p).adicCompletion ℚ ≃+* ℚ_[p], Continuous e ∧ ∀ a, ‖e a‖ ≤ 1 ↔ ‖a‖ ≤ 1 := by
  have (v : GaussianFoundations.Ideles.Place ℚ) (P : Nat.Primes) (h : primesEquiv v = P) : ∃ e : v.adicCompletion ℚ ≃+* ℚ_[P], Continuous e ∧ ∀ a, ‖e a‖ ≤ 1 ↔ ‖a‖ ≤ 1 := by
    subst h
    have b := adicCompletion.padicEquiv_bijOn v
    generalize adicCompletion.padicEquiv v = e at b
    obtain ⟨⟨e, m, a, _⟩, c, _⟩ := e
    exact ⟨⟨e, m, a⟩, c, fun x => Iff.trans ((Set.ext_iff.1 b.image_eq (e x)).symm.trans e.injective.mem_set_image) GaussianFoundations.Ideles.mem_integers⟩
  exact this (place p) ⟨p, Fact.out⟩ (primesEquiv.apply_symm_apply _)

def toPadic : (place p).adicCompletion ℚ ≃+* ℚ_[p] := (exists_local p).choose

def ev : 𝔸f →+* ℚ_[p] := (toPadic p).toRingHom.comp <| RingHom.comp ⟨⟨⟨fun z => z (place p), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩ toFinite.toRingHom

theorem toPadic_ev (x : 𝔸) : toPadic p (GaussianFoundations.Ideles.ev (place p) (toAdele x)) = ev p x.2 := rfl

@[fun_prop] theorem continuous_ev : Continuous (ev p) :=
  ((exists_local p).choose_spec.1.comp ((GaussianFoundations.Ideles.continuous_ev (place p)).comp (continuous_toAdele.comp (.prodMk_right 0)))).congr fun y => toPadic_ev p (0, y)

@[simp] theorem ev_algebraMap (q : ℚ) : ev p (algebraMap ℚ 𝔸f q) = q := eq_ratCast ((ev p).comp (algebraMap ℚ 𝔸f)) q
@[simp] theorem ev_smul (q : ℚ) (y : 𝔸f) : ev p (q • y) = q * ev p y := by rw [Algebra.smul_def, map_mul, ev_algebraMap]

theorem mem_Zhat_iff : y ∈ Zhat ↔ ∀ (p : ℕ) [Fact p.Prime], ‖ev p y‖ ≤ 1 := by
  have (p : ℕ) [Fact p.Prime] : ‖ev p y‖ ≤ 1 ↔ ‖GaussianFoundations.Ideles.ev (place p) (toAdele (0, y))‖ ≤ 1 := by
    rw [← toPadic_ev p (0, y)]; exact (exists_local p).choose_spec.2 _
  refine ⟨fun h p _ => (this p).2 (h _), fun h v => ?_⟩
  obtain ⟨p, rfl⟩ := place_surjective v
  exact (this p).1 (h p)

theorem mem_multiples_iff_ev (n : q ≠ 0) : y ∈ multiples q ↔ ∀ (p : ℕ) [Fact p.Prime], ‖ev p y‖ ≤ ‖(q : ℚ_[p])‖ := by
  rw [mem_multiples_iff n, mem_Zhat_iff]
  exact forall₂_congr fun p _ => by rw [ev_smul, Rat.cast_inv, norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 (mod_cast n))]

theorem ext_ev (h : ∀ (p : ℕ) [Fact p.Prime], ev p y = ev p z) : y = z :=
  sub_eq_zero.1 (eq_zero_of_multiples fun N n => (mem_multiples_iff_ev (by simpa)).2 fun p _ => by simp [h p])

theorem norm_toPadic (a) : ‖toPadic p a‖ ≤ 1 ↔ ‖a‖ ≤ 1 := (exists_local p).choose_spec.2 a

theorem exists_adele {K : Type} [Field K] [NumberField K] (b : ∀ v : GaussianFoundations.Ideles.Place K, v.adicCompletion K) (h : ∀ᶠ v in cofinite, ‖b v‖ ≤ 1) :
    ∃ z, ∀ v, GaussianFoundations.Ideles.ev v z = b v := ⟨(0, ⟨b, h.mono fun _ => GaussianFoundations.Ideles.mem_integers.2⟩), fun _ => rfl⟩

theorem ev_surjective {K : Type} [Field K] [NumberField K] (v : GaussianFoundations.Ideles.Place K) : Function.Surjective (GaussianFoundations.Ideles.ev v) := fun a => by
  classical
  obtain ⟨z, h⟩ := exists_adele (Pi.single v a) ((eventually_cofinite_ne v).mono fun w n => by simp [n])
  exact ⟨z, by simp [h]⟩

theorem exists_ev (a : ∀ p : Nat.Primes, ℚ_[p]) (h : ∀ᶠ p in cofinite, ‖a p‖ ≤ 1) : ∃ y, ∀ p : Nat.Primes, ev p y = a p := by
  obtain ⟨e, m⟩ : ∃ e : Nat.Primes ≃ GaussianFoundations.Ideles.Place ℚ, ∀ p : Nat.Primes, e p = place p := ⟨(primesEquiv (R := 𝓞 ℚ)).symm, fun p => by rw [place]; rfl⟩
  have (v : GaussianFoundations.Ideles.Place ℚ) : ∃ z : GaussianFoundations.Ideles.Adele ℚ, ∀ p : Nat.Primes, place p = v → toPadic p (GaussianFoundations.Ideles.ev (place p) z) = a p := by
    obtain ⟨p, rfl⟩ := place_surjective v
    obtain ⟨z, k⟩ := ev_surjective (place p) ((toPadic p).symm (a p))
    refine ⟨z, fun q n => ?_⟩
    obtain rfl : q = p := e.injective (by rwa [m, m])
    rw [k, RingEquiv.apply_symm_apply]
  choose b k using this
  obtain ⟨z, c⟩ := exists_adele (fun v => GaussianFoundations.Ideles.ev v (b v)) <| Eventually.filter_mono e.surjective.le_map_cofinite <| eventually_map.2 <| h.mono fun p l => by
    rwa [m, ← norm_toPadic, k _ p rfl]
  obtain ⟨x, rfl⟩ := toAdele.surjective z
  exact ⟨x.2, fun p => by rw [← toPadic_ev, c, k _ p rfl]⟩

attribute [irreducible] ev

theorem exists_single (a : ℚ_[p]) : ∃ y, ev p y = a ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ev ℓ y = 0 := by
  let P : Nat.Primes := ⟨p, Fact.out⟩
  obtain ⟨y, h⟩ := exists_ev (Pi.single (M := fun p : Nat.Primes => ℚ_[p]) P a) ((eventually_cofinite_ne P).mono fun _ n => by rw [Pi.single_eq_of_ne n]; simp)
  have z (Q : Nat.Primes) (n : Q ≠ P) : ev Q y = 0 := by rw [h, Pi.single_eq_of_ne n]
  exact ⟨y, (h P).trans (Pi.single_eq_same ..), fun ℓ _ n => (z ⟨ℓ, Fact.out⟩ fun e => n (congrArg Subtype.val e))⟩

theorem exists_singleHom : ∃ s : ℚ_[p] →ₙ+* 𝔸f, ∀ a, ev p (s a) = a ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ev ℓ (s a) = 0 := by
  choose s a b using exists_single p
  suffices (∀ x y, s (x * y) = s x * s y) ∧ s 0 = 0 ∧ ∀ x y, s (x + y) = s x + s y from ⟨⟨⟨s, this.1⟩, this.2.1, this.2.2⟩, fun x => ⟨a x, b x⟩⟩
  refine ⟨fun _ _ => ?_, ?_, fun _ _ => ?_⟩ <;> refine ext_ev fun ℓ _ => ?_ <;> obtain rfl | n := eq_or_ne ℓ p <;> simp [*]

def single : ℚ_[p] →ₙ+* 𝔸f := (exists_singleHom p).choose

@[simp] theorem ev_single (a) : ev p (single p a) = a := ((exists_singleHom p).choose_spec a).1

variable {p} in
theorem ev_single_ne (n : ℓ ≠ p) (a) : ev ℓ (single p a) = 0 := ((exists_singleHom p).choose_spec a).2 ℓ n

theorem single_injective : Function.Injective (single p) := Function.LeftInverse.injective (ev_single p)

theorem mul_single (y a) : y * single p a = single p (ev p y * a) := ext_ev fun ℓ _ => by obtain rfl | n := eq_or_ne ℓ p <;> simp [ev_single_ne, *]
variable {p} in
theorem single_mem_multiples (n : q ≠ 0) {a} : single p a ∈ multiples q ↔ ‖a‖ ≤ ‖(q : ℚ_[p])‖ := (mem_multiples_iff_ev n).trans
  ⟨fun h => ev_single p a ▸ h p, fun h ℓ _ => by
    obtain rfl | n := eq_or_ne ℓ p
    exacts [by rwa [ev_single], by rw [ev_single_ne n, norm_zero]; positivity]⟩

variable {p} in
theorem single_mem_Zhat {a} : single p a ∈ Zhat ↔ ‖a‖ ≤ 1 := by simpa using single_mem_multiples one_ne_zero (a := a)

@[fun_prop] theorem continuous_single : Continuous (single p) := by
  refine continuous_of_tendsto_nhds_zero (single p) (hasBasis_multiples.tendsto_right_iff.2 fun N n => ?_)
  filter_upwards [tendsto_norm_zero.eventually_le_const (norm_pos_iff.2 (Nat.cast_ne_zero (R := ℚ_[p]).2 n))] with a h
  exact (single_mem_multiples (by simpa)).2 (by rwa [Rat.cast_natCast])

end Grand.𝔸
