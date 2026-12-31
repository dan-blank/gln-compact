import ArtinConjecture.AllFields.BaseChange.Units.FullLevel
import ArtinConjecture.AllFields.Monodromy.AmpleLevels
noncomputable section
namespace ArtinAllFields.GaloisLifts.LocalTorusTorsion
open ArtinSoluble Function Subgroup BaseChange₃.UnitsAndCharacters
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {w : Place p} {v : F.Prime} {g τ φ : 𝔾 p}

theorem unit_one_add (y : ℤ_[p]) : IsUnit (1 + p * y) := by
  simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (mul_mem_nonunits_left (b := -y) PadicInt.p_nonunit)

theorem gen_prime (d : ¬ v.place.IsDeep F.G) : ∃ z o, zpowers z = CommGroup.torsion v.H ∧ orderOf z = p ^ o ∧
    ∀ m, m ≤ o ↔ ∀ g : F.G, ↑g ∈ v.place.D → (p : ℤ_[p]) ^ m ∣ eps p g - 1 := by
  obtain ⟨z, hz⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).1 (isCyclic_of_socle (isOfFinOrder_rt v) socle)
  have fin : IsOfFinOrder z := hz.le (mem_zpowers z)
  obtain ⟨o, ho⟩ := exists_orderOf_eq_prime_pow_iff.2 (IsFiniteZpModule.exists_pow_eq_one fin)
  obtain ⟨s, pos, hs⟩ := F.q_spec
  have hr := (orderOf_rootOfUnity d).trans hs
  have le {y : v.H} {m} (h : orderOf y = p ^ m) : m ≤ o := (Nat.pow_dvd_pow_iff_le_right hp.1.one_lt).1
    (h ▸ ho ▸ orderOf_dvd_of_mem_zpowers (hz.ge (orderOf_pos_iff.1 (h ▸ pow_pos hp.1.pos m))))
  refine ⟨z, o, hz, ho, fun m => ?_⟩
  obtain l | l := le_total m s
  · exact iff_of_true (l.trans (le hr)) fun g _ => (pow_dvd_pow _ l).trans ⟨F.dε g, sub_eq_of_eq_add' ((F.ε_eq g).trans (by simp [hs]))⟩
  obtain ⟨r, rfl⟩ := exists_add_of_le l
  have key (g : F.G) : (p : ℤ_[p]) ^ (s + r) ∣ eps p g - 1 ↔ rd (p ^ r) (F.dε g) = 0 := by
    rw [show (eps p g : ℤ_[p]) = _ from F.ε_eq g, add_sub_cancel_left, pow_add, ← Nat.cast_pow, ← hs, mul_dvd_mul_iff_left F.cast_q_ne_zero,
      rd_eq_zero_iff_dvd, Nat.cast_pow]
  simp only [key]
  refine ⟨fun l g hg => ?_, fun h => ?_⟩
  · obtain ⟨a, e : z ^ a = _⟩ := fin.mem_powers_iff_mem_zpowers.2 (hz.ge (isOfFinOrder_rt v))
    obtain ⟨b, rfl⟩ : p ^ r ∣ a := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.1.pos s) (pow_add p s r ▸ (pow_dvd_pow p l).trans
      (ho ▸ orderOf_dvd_of_pow_eq_one (by rw [pow_mul', e, ← hs, rt_pow_q_eq_one])))
    obtain ⟨c, k⟩ := (reciprocity_rt (p ^ r) v).mem_B1.2 ⟨z ^ b, by rw [← e, pow_mul']⟩
    have k := k g hg
    simp only [mu_apply, F.ε_eq, map_add, map_mul, map_one, map_natCast] at k
    have : IsNilpotent (F.q * c) := ⟨r, by rw [mul_pow, ← Nat.cast_pow, hs, pow_right_comm, Nat.cast_pow, ZMod.natCast_self, zero_pow pos.ne', zero_mul]⟩
    exact this.isUnit_one_sub.mul_right_eq_zero.1 (by linear_combination k)
  · obtain ⟨y, e⟩ := (reciprocity_rt (p ^ r) v).mem_B1.1 ⟨0, fun g hg => by simp [h g hg]⟩
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_one.2 pos
    rw [add_right_comm]
    refine le (y := y) (orderOf_eq_prime_pow ?_ (by rw [add_right_comm, pow_add, pow_mul', e, ← hs, rt_pow_q_eq_one]))
    rw [pow_add, pow_mul', e, ← orderOf_dvd_iff_pow_eq_one, hr, Nat.pow_dvd_pow_iff_le_right hp.1.one_lt]; omega

theorem not_deep_place (d : ¬ w.IsDeep F.G) : ¬ (F.prime w).place.IsDeep F.G := fun h =>
  d (by simpa [← F.mover_smul] using h.smul (inv_mem (F.mover_mem w)))

variable (S w) in
def tor : Subgroup S.H := (CommGroup.torsion _).map (S.incl (F.prime w)).toMonoidHom

theorem incl_inj (hw : w ∈ S) : Injective (S.incl (F.prime w)).toMonoidHom := LeftInverse.injective (S.proj_incl ⟨_, S.prime_mem_primes.2 hw⟩)

theorem exists_loc (x : (F.prime w).H) : ∃ g ∈ w.D ⊓ F.G, S.loc w g = S.incl _ x :=
  let ⟨g, h, e⟩ := Ov.lc_surj ⟨w, rfl⟩ x; ⟨g, ⟨h, g.2⟩, congrArg _ e⟩

theorem mem_tor (hw : w ∈ S) {x} : x ∈ tor S w ↔ IsOfFinOrder x ∧ ∃ g ∈ w.D ⊓ F.G, S.loc w g = x :=
  ⟨by rintro ⟨x, h, rfl⟩; exact ⟨MonoidHom.isOfFinOrder _ h, exists_loc x⟩,
    by rintro ⟨h, g, -, rfl⟩; exact ⟨_, (incl_inj hw).isOfFinOrder_iff.1 h, rfl⟩⟩

theorem inertia_mem (hw : w ∈ S) (t : w ∉ pPlaces p) (d : ¬ w.IsDeep F.G) (h : g ∈ w.I ⊓ F.G) : S.loc w g ∈ tor S w := by
  obtain ⟨c, m, -, -, z, -⟩ := F.exists_cyc
  obtain ⟨f, e⟩ := S.mem_homs_iff.1 (m S)
  let o : Ov (F.prime w) := ⟨w, rfl⟩
  let χ : Ch (F.prime w).H ℤ_[p] := ⟨_, comp_mem_additiveCharacters (toAdd_hom_mem_Ch f) (S.art.comp (S.incl _))⟩
  have hχ (g : F.G) (h : ↑g ∈ w.D) : χ.1 (o.lc g) = 0 ↔ F.ε g = 1 := by rw [← z, e, ← S.artin_loc hw g h]; rfl
  have r : rk (F.prime w).H ℤ_[p] = 1 := by rw [rk_local_padic, if_neg (not_deep_place d), ← F.mover_smul]; simp [Dual.pDeg, t]
  obtain ⟨a, ha, ne⟩ := not_forall₂.1 (mt isDeep_iff_dε.2 d)
  obtain ⟨n, q, -, -, k⟩ := IsFiniteZpModule.exists_torus (F.prime w).H
  obtain ⟨b, hb⟩ := finrank_le_one_iff.1 r.le
  obtain ⟨x, hx⟩ := hb χ
  rw [← hx] at hχ
  have : b.1 (o.lc ⟨g, h.2⟩) = 0 := (mul_eq_zero.1 ((hχ ⟨g, h.2⟩ (w.I_le_D h.1)).2 (Cheb.eps_I t h.1))).resolve_left fun z =>
    ne (dε_eq_zero.2 ((hχ a ha).1 (by simp [z])))
  refine ⟨o.lc ⟨g, h.2⟩, (k _).2 (funext fun i => ?_), rfl⟩
  obtain ⟨y, hy⟩ := hb ⟨_, toAdd_hom_mem_Ch ((IsFiniteZpModule.coord i).comp q).toMonoidHom⟩
  exact congr($(hy).1 _).symm.trans (mul_eq_zero_of_right y this)

theorem tau_char (t : w ∉ pPlaces p) (d : ¬ w.IsDeep F.G) (h : w.IsTau F.G τ) : ∃ y ∈ DiscreteCohomology.Z1 (tr F p) w.D, y ⟨τ, h.1.2⟩ = 1 := by
  obtain ⟨φ, f⟩ := w.exists_isFrob F.K
  let c g : ℤ_[p] := (eps p φ - 1) * w.tame g - (eps p g - 1) * w.tame φ
  have cc : Continuous c := 
    (continuous_const.mul w.continuous_tame).sub (((Units.continuous_val.comp (eps p).continuous).sub continuous_const).mul continuous_const)
  have mul a b : c (a * b) = c a + eps p a * c b := by simp only [c, w.tame_mul, map_mul, Units.val_mul]; ring
  have one : c 1 = 0 := by simpa using mul 1 1
  have ci {g} (h : g ∈ w.I) : c g = (eps p φ - 1) * w.tame g := by simp [c, Cheb.eps_I t h]
  have ne : c τ ≠ 0 := ci h.1.1 ▸ mul_ne_zero (sub_ne_zero.2 fun e => d ((f.isDeep_iff t).2 (Units.ext e))) (h.tame_ne_zero t)
  let H : Subgroup (𝔾 p) := ⟨⟨⟨{g | c τ ∣ c g}, fun {a b} x y => show c τ ∣ c _ from mul a b ▸ dvd_add x (Dvd.dvd.mul_left y _)⟩, by simp [one]⟩,
    fun {a} x => (dvd_add_left (Dvd.dvd.mul_left x (eps p a⁻¹))).1 (by rw [← mul, inv_mul_cancel, one]; exact dvd_zero _)⟩
  have emb := (continuous_const_mul (c τ)).isClosedEmbedding (mul_right_injective₀ ne)
  have le : ∀ g ∈ w.D ⊓ F.G, ∃ y, c g = c τ * y := f.D_le (H := H)
    (by convert emb.isClosed_range.preimage cc; exact Set.ext fun _ => exists_congr fun _ => eq_comm)
    (fun g k => show c τ ∣ c g by rw [ci h.1.1, ci k.1]; exact mul_dvd_mul_left _ (h.2 g k)) ⟨0, by simp [c]⟩
  choose! y e using le
  refine ⟨fun g => rd p (y g), mu_p (F := F) ▸ mem_Z1_of_continuous_of_cocycle (continuous_padicReduction.comp (emb.continuous_iff.2
    ((cc.comp continuous_subtype_val).congr fun g => e g g.2))) fun a b ha hb => ?_, ?_⟩
  · have := mul a b
    rw [e a ⟨ha, a.2⟩, e b ⟨hb, b.2⟩, e _ ⟨mul_mem ha hb, (a * b).2⟩, mul_left_comm, ← mul_add, mul_right_inj' ne] at this
    rw [coe_mul, this, map_add, map_mul, mu_apply]; rfl
  · simp only [(left_eq_mul₀ ne).1 (e τ ⟨w.I_le_D h.1.1, h.1.2⟩), map_one]

theorem tor_tau (hw : w ∈ S) (t : w ∉ pPlaces p) (d : ¬ w.IsDeep F.G) (h : w.IsTau F.G τ) : tor S w = zpowers (S.loc w τ) := by
  have m := inertia_mem hw t d h.1
  refine le_antisymm ?_ (zpowers_le.2 m)
  obtain ⟨z, o, hz, ho, -⟩ := gen_prime (not_deep_place d)
  obtain ⟨y, c, one⟩ := tau_char t d h
  let v : Ov (F.prime w) := ⟨w, rfl⟩
  obtain ⟨χ, c, e⟩ := v.exists_additiveCharacter_comp_lc c
  obtain ⟨a, k : z ^ a = v.lc ⟨τ, h.1.2⟩⟩ := (IsOfFinOrder.mem_powers_iff_mem_zpowers (hz.le (mem_zpowers z))).2
    (hz.ge ((incl_inj hw).isOfFinOrder_iff.1 ((mem_tor hw).1 m).1))
  rw [e _ (w.I_le_D h.1.1), comp_apply, ← k, additiveCharacter_pow c] at one
  obtain ⟨b, e⟩ := exists_pow_eq_self_of_coprime (x := z) (ho ▸ ((ZMod.isUnit_iff_coprime a p).1 (.of_mul_eq_one _ one)).pow_right o)
  rw [tor, ← hz, MonoidHom.map_zpowers, zpowers_le, ← e, k, map_pow]
  exact npow_mem_zpowers _ b

end ArtinAllFields.GaloisLifts.LocalTorusTorsion
