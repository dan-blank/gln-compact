import ArtinConjecture.SolubleLayers.TwistPolynomials.FieldsChebotarev
namespace ArtinSoluble.G
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {v : Place p} {W Z F : Set (Place p)}

theorem Reached.le_K (h : Reached D L) : L ≤ D.K := (Fld.ok h).1
theorem Reached.N_le (h : Reached D L) : D.N ≤ L := (Fld.ok h).2.1
theorem Reached.rot_surj (h : Reached D L) (a : ZMod p) : ∃ g ∈ L, g ∈ D.Kω ∧ D.rot g = a := by
  obtain ⟨g, hg, o, n⟩ : ∃ g ∈ L, g ∈ D.Kω ∧ D.rot g ≠ 0 := by
    obtain ⟨le, n⟩ | k := (Fld.ok h).2.2
    · obtain ⟨g, hg, n⟩ := SetLike.not_le_iff_exists.1 n
      exact ⟨g, hg, le hg, fun e => n (D.mem_K1.2 ⟨le hg, e⟩)⟩
    obtain ⟨g, hg, e⟩ := D.rot_surj 1
    have gF := D.K_le_F (D.Kω_le_K hg)
    have sF := D.K_le_F D.σ_mem_K
    refine ⟨_, ?_, mul_mem (D.conj_mem_Kω sF hg) (inv_mem hg), by simpa [Fld.rot_comm sF D.ω_σ hg, e] using Fld.two_ne D⟩
    simpa [mul_assoc] using mul_mem (k _ D.σ_mem_K D.σ_sq) (inv_mem (k _ (D.conj_mem_K gF D.σ_mem_K) (by simpa using D.conj_mem_N gF D.σ_sq)))
  exact ⟨g ^ (a / D.rot g).val, pow_mem hg _, pow_mem o _, by rw [D.rot_pow o]; simp [n]⟩
theorem Reached.of_le (h : Reached D L') (h1 : L' ≤ L) (h2 : L ≤ D.Kω) : Reached D L :=
  Fld.reached_Kω (h.N_le.trans h1) h2 (Fld.not_le_K1 ((h.rot_surj 1).imp fun _ k => ⟨h1 k.1, k.2.2⟩))
theorem even_rk (h : L ≤ D.K) : Even (rk D L) := by
  rw [rk, ← Subgroup.relIndex_mul_relIndex _ D.K.toSubgroup _ h D.K_le_E,
    ← Subgroup.relIndex_mul_relIndex D.K.toSubgroup D.kF D.E.E D.K_le_kF fun _ h => h.2]
  refine ((Even.mul_right (Nat.not_odd_iff_even.1 fun o => ?_) _).mul_left _).mul_left _
  have jF : complexConjugation p ∈ D.F := by simpa using D.F_real 1
  refine (by simpa using D.Kc_totallyComplex 1 : complexConjugation p ∉ D.Kc) (D.mem_Kc.2 (.inr (Fld.of_sq (L := D.kF)
    ⟨D.K_le_kF, fun _ h _ => D.conj_mem_K h.1⟩ o ⟨D.F.toSubgroup.mul_mem (inv_mem D.c_mem_F) jF, (Subgroup.mul_mem_iff_of_index_two D.E.index_eq).2 ?_⟩ ?_)))
  · simpa [D.c_notMem_E] using D.E.complex 1
  · simpa [mul_assoc, inv_eq_of_mul_eq_one_left complexConjugation_sq₂] using mul_mem (show _ ∈ D.K from D.N_le_K (inv_mem D.c_sq)) (D.c_central _ jF)
theorem rk_eq (h : L ≤ D.K) (h' : L' ≤ L) : rk D L' = L'.toSubgroup.relIndex L * rk D L := by
  rw [rk, rk, ← Subgroup.relIndex_mul_relIndex _ L.toSubgroup _ h' (h.trans D.K_le_E), mul_left_comm]
theorem IsLayer.isFld (h : IsLayer D L) : IsFld D L := by
  obtain rfl | ⟨B, s, rfl⟩ := h
  · exact ⟨.K, fun _ => D.conj_mem_K D.c_mem_F⟩
  obtain ⟨g, hg, e⟩ := D.rot_surj 1
  exact ⟨Fld.reached_Kω B.N_le B.le_Kω (Fld.not_le_K1 ((s g hg).imp fun _ k => ⟨k.1, k.2.1.trans e⟩)), B.conj_mem _ D.conjugation_mem_conjugationFixedField⟩
theorem IsLayer.conj_mem (h : IsLayer D L) : ∀ g ∈ D.Kc, ∀ x ∈ L, g * x * g⁻¹ ∈ L := by
  obtain rfl | ⟨B, -, rfl⟩ := h
  exacts [fun _ h _ => D.conj_mem_K (D.basicData_Kc_le_F h), B.conj_mem]
theorem IsLayer.unram (h : IsLayer D L) : ∀ v ∉ pPlaces p, ¬ D.Good v → v.Unram D.K L := by
  obtain rfl | ⟨B, -, rfl⟩ := h
  exacts [fun _ _ _ => inf_le_right, B.unram]
theorem not_inert (hL : L ≤ D.K) (h : v ∈ pPlaces p ∨ D.Good v) : ¬ Inert D L v := fun i => h.elim (D.c_notMem_prime_of_mem_pPlaces · (Fld.up hL i)) (·.c_notMem_prime (Fld.up hL i))
theorem step_Kω : IsLayer D D.Kω ∧ Step D D.K D.Kω :=
  have h : IsLayer D D.Kω := .inr ⟨⊤, Setting.Layer.safe_top, rfl⟩
  ⟨h, IsLayer.isFld (.inl rfl), h.isFld, ⟨D.Kω_le_K, fun _ h _ => D.conj_mem_Kω (D.K_le_F h)⟩, .inl ⟨rfl, rfl⟩,
    fun w _ _ h => D.K1_le_Kω (D.K1_unram w ⟨h.1, D.K_le_F h.2⟩)⟩
theorem IsLayer.induction {P : LimitField p → Prop} (h : IsLayer D L) (h' : IsLayer D L') (le : L' ≤ L) (base : P L)
    (step : ∀ M M', IsLayer D M → IsLayer D M' → L' ≤ M' → M ≤ L → Step D M M' → P M → P M') : P L' := by
  obtain rfl | ⟨B', s, rfl⟩ := h'
  · rwa [le_antisymm le h.isFld.1.le_K]
  obtain ⟨B, l1, l2, b⟩ : ∃ B : D.Layer, B'.U ≤ B.U ∧ B.U ≤ L ∧ P B.U := by
    obtain rfl | ⟨B, -, rfl⟩ := h
    exacts [⟨⊤, B'.le_Kω, D.Kω_le_K, step _ _ (.inl rfl) step_Kω.1 B'.le_Kω le_rfl step_Kω.2 base⟩, ⟨B, le, le_rfl, base⟩]
  refine Fld.ind (P := fun M => ∀ A : D.Layer, A.U = M → B'.U ≤ M → M ≤ B.U → P M) _ ?_ B' rfl le_rfl l1
  rintro _ ih A' rfl a1 a2
  obtain e | lt := a2.eq_or_lt
  · rwa [e]
  obtain ⟨A, lt, l, e⟩ := Fld.layer_step lt
  have k : IsLayer D A.U := .inr ⟨A, s.mono (a1.trans lt.le), rfl⟩
  have k' : IsLayer D A'.U := .inr ⟨A', s.mono a1, rfl⟩
  exact step _ _ k k' a1 (l.trans l2) ⟨k.isFld, k'.isFld, ⟨lt.le, fun g hg => A'.conj_mem g (D.setting_le_conjugationFixedField (A.le_K hg))⟩, .inr e,
    fun w i _ h => A'.unram w (fun h => not_inert A.le_K (.inl h) i) (fun h => not_inert A.le_K (.inr h) i) ⟨h.1, A.le_K h.2⟩⟩
    (ih _ lt A rfl (a1.trans lt.le) l)
theorem RealExt.isFld (h : RealExt D L L') (hL : IsFld D L) : IsFld D L' := by
  obtain ⟨g, hg, o, e⟩ := hL.1.rot_surj (-2)⁻¹
  exact ⟨Fld.reached_of hL.1 (Fld.pExt (Fld.real_galois h) h.pPow) le_rfl h.le (Fld.not_le_K1 ⟨_, h.real g hg, by
    rw [Fld.rot_comm D.c_mem_F D.ω_c o, e, mul_inv_cancel₀ (neg_ne_zero.2 (Fld.two_ne D))]⟩),
    fun g hg => by simpa using mul_mem (h.real g (h.le hg)) hg⟩
theorem Line.smul (h : Line D v) {g : 𝔾 p} (hg : g ∈ D.Kc) : Line D (g • v) := by
  have gF := D.basicData_Kc_le_F hg
  refine ⟨h.deep.conj (Fld.nm_of_mem_Kc₂ hg), mt (D.R_primeSet.stable.smul_mem_iff gF).1 h.notMem, h.kind.imp ?_ ?_⟩
  · rintro ⟨q, hq⟩
    exact ((D.isPrimeSet_primesUnderProbes {q}).stable g hg v ⟨q, by simp, hq⟩).imp fun _ h => h.2
  rintro ⟨good, φ, fr, k⟩
  refine ⟨(D.good_smul gF).2 good, _, fr.conj (Fld.nm_of_mem_Kc₂ hg), k.imp ?_ ?_⟩
  · exact fun ⟨a, b⟩ => ⟨D.conj_mem_K1 gF a, (Fld.act_surj hg).forall₂.2 fun i j e => congrArg _ (b (Fld.ξ_conj hg a e))⟩
  rintro ⟨o, j, b⟩
  have a : φ * φ ∈ D.K1 := D.mem_K1.2 ⟨Fld.sq_mem (D.setting_le_conjugationFixedField fr.1), by simp [D.rot_mul _ (D.K_le_F fr.1) _ (D.K_le_F fr.1), o]⟩
  rw [conj_mul]
  exact ⟨by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, o], D.act g j, (Fld.act_surj hg).forall.2 fun i e => congrArg _ (b i (Fld.ξ_conj hg a e))⟩
theorem probe_line_and_inert (q : D.Probe) (hL : Reached D L) : Line D q.w ∧ Inert D L q.w :=
  let ⟨_, hn, d⟩ := q.c_fixes
  ⟨⟨q.isDeep.deep, fun h => q.not_good (D.R_good h), .inl ⟨q, q.w.mem_prime_self _⟩⟩, _, hL.N_le (mul_mem D.c_sq hn),
    by rw [mul_assoc, mul_smul, Place.mem_D.1 d]⟩
theorem Lines.invol (h : Lines D L w c) (hL : IsFld D L) : Function.Involutive c := fun i =>
  h.distinct _ _ (Fld.tr (Fld.sy (Fld.cc hL _)) (Fld.tr ((Fld.nm_c_of_isFld hL).prime (h.conj i)) (h.conj _)))
theorem Lines.inert_iff (h : Lines D L w c) (i) : Inert D L (w i) ↔ c i = i :=
  ⟨fun k => h.distinct _ _ (Fld.tr (Fld.sy k) (h.conj i)), fun e => by have := h.conj i; rwa [e] at this⟩
theorem Lines.cSet [Finite ι] (h : Lines D L w c) (hL : IsFld D L) : IsCStablePrimeSet D L (primesOf L (Set.range w)) :=
  ⟨isPrimeSet_primesOf _ ((Set.finite_range w).image _), by
    rintro v ⟨_, ⟨i, rfl⟩, k⟩; exact ⟨_, ⟨c i, rfl⟩, Fld.tr ((Fld.nm_c_of_isFld hL).prime k) (h.conj i)⟩⟩
theorem Lines.comp (h : Lines D L w c) {f : ι' → ι} (hf : Function.Injective f) {c' : ι' → ι'} (e : ∀ i, f (c' i) = c (f i)) : Lines D L (w ∘ f) c' :=
  ⟨fun _ => h.line _, fun _ => h.unram _, fun _ _ k => hf (h.distinct _ _ k), fun i => by simpa [e] using h.conj (f i)⟩
theorem Lines.sum {c' : ι' → ι'} (h : Lines D L w c) (h' : Lines D L w' c') (n : ∀ a, New (Set.range w) (w' a)) :
    Lines D L (Sum.elim w w') (Sum.map c c') := by
  refine ⟨Sum.forall.2 ⟨h.line, h'.line⟩, Sum.forall.2 ⟨h.unram, h'.unram⟩, ?_, Sum.forall.2 ⟨h.conj, h'.conj⟩⟩
  rintro (i | i) (j | j) k
  exacts [congrArg _ (h.distinct _ _ k), (n j _ ⟨i, rfl⟩ (Fld.char_eq k)).elim, (n i _ ⟨j, rfl⟩ (Fld.char_eq k).symm).elim, congrArg _ (h'.distinct _ _ k)]
theorem exists_over [Finite ι] (h : Distinct L w) (le : L' ≤ L) : ∃ (n : ℕ) (w' : Fin n → Place p) (π : Fin n → ι), Over L L' w w' π := by
  obtain ⟨n, w', r⟩ := ((isPrimeSet_primesOf L.toSubgroup ((Set.finite_range w).image _)).mono (L := L'.toSubgroup) le).exists_reps
  choose π hπ using fun a => Set.exists_range_iff.1 (r.mem a)
  exact ⟨n, w', π, h, fun i j ⟨g, a, b⟩ => r.inj i j g a b, hπ, fun i v hv => r.surj v ⟨_, ⟨i, rfl⟩, hv⟩⟩
theorem Over.exists_action (o : Over L L' w w' π) (g : IsGaloisExt L.toSubgroup L') : ∃ ρ : L.toSubgroup →* Equiv.Perm ι',
    (∀ x a b, ρ x a = b ↔ (x : 𝔾 p) • w' a ∈ (w' b).prime L') ∧ (∀ a b, π a = π b ↔ ∃ x, ρ x a = b) ∧
    ∀ x a, (w (π a)).Split L L' → (ρ x a = a ↔ (x : 𝔾 p) ∈ L') := by
  have m : ∀ (x : L.toSubgroup) a, x.1 • w' a ∈ (w (π a)).prime L := fun x a => Fld.tr ⟨x, x.2, rfl⟩ (o.mem a)
  choose f hf using fun x a => o.surj _ _ (m x a)
  have k : ∀ x a b, f x a = b ↔ x.1 • w' a ∈ (w' b).prime L' := fun x a b =>
    ⟨fun e => e ▸ hf x a, fun h => o.upper _ _ (Fld.tr (Fld.sy h) (hf x a))⟩
  let _ : MulAction L.toSubgroup ι' :=
    { smul := f
      one_smul := fun a => (k _ _ _).2 ⟨1, one_mem _, rfl⟩
      mul_smul := fun x y a => (k _ _ _).2 (by rw [Subgroup.coe_mul, mul_smul]; exact Fld.tr ((Fld.nm g x.2).prime (hf y a)) (hf x _)) }
  refine ⟨MulAction.toPermHom _ _, k, fun a b => ⟨fun e => ?_, fun ⟨x, e⟩ => ?_⟩, fun x a s => (k x a a).trans ⟨?_, fun h => ⟨x, h, rfl⟩⟩⟩
  · obtain ⟨x, hx, e⟩ := Fld.tr (o.mem b) (e ▸ Fld.sy (o.mem a))
    exact ⟨⟨x, hx⟩, (k _ _ _).2 ⟨1, one_mem _, (one_smul _ _).trans e.symm⟩⟩
  · exact o.lower _ _ (Fld.tr (Fld.sy (Fld.tr (Fld.up g.le ((k x a b).1 e)) (o.mem b))) (m x a))
  · obtain ⟨y, hy, e⟩ := o.mem a
    rw [← Fld.NormalisesLimitField.split (Place.Aux.conj_iff hy) (Fld.nm g hy), e] at s
    rintro ⟨z, hz, e⟩
    exact Place.Aux.mem hz (s ⟨Place.mem_D.2 (by rw [mul_smul, ← e, inv_smul_smul]), L.toSubgroup.mul_mem (inv_mem (g.le hz)) x.2⟩)
theorem Over.card_fibre (o : Over L L' w w' π) (g : IsGaloisExt L.toSubgroup L') (i) :
    Nat.card {a // π a = i} * deg L L' (w i) = L'.toSubgroup.relIndex L := by
  have r : IsReps L' ((w i).prime L) fun a : {a // π a = i} => w' a := ⟨by rintro ⟨a, rfl⟩; exact o.mem a, fun v hv =>
    let ⟨a, h⟩ := o.surj i v hv
    ⟨⟨a, o.lower _ _ (Fld.tr (Fld.sy hv) (Fld.tr (Fld.up g.le h) (o.mem a)))⟩, h⟩, fun a b x h e => Subtype.ext (o.upper _ _ ⟨x, h, e⟩)⟩
  choose x hx e using r.mem
  have : Finite {a // π a = i} := .of_injective (fun a => (QuotientGroup.mk (x a)⁻¹ : 𝔾 p ⧸ L'.toSubgroup)) fun a b h =>
    r.inj a b _ (QuotientGroup.eq.1 h.symm) (by simp [← e, mul_smul])
  have := Fintype.ofFinite {a // π a = i}
  rw [← r.sum_relIndex g.le, Nat.card_eq_fintype_card]
  exact (Finset.sum_const_nat fun a _ => by rw [← e]; exact Fld.NormalisesLimitField.deg (Place.Aux.conj_iff (hx a)) (Fld.nm g (hx a))).symm

theorem exists_good_line (h : IsLayer D L) {g : 𝔾 p} (hg : g ∈ D.Kω) (hF : Bdd F) :
    ∃ v φ, Line D v ∧ D.Good v ∧ New F v ∧ v.I ≤ L ∧ v.IsFrob D.K φ ∧ φ ∈ D.K1 ∧ g⁻¹ * φ ∈ L := by
  obtain ⟨l, hl, o, r, e⟩ : ∃ l ∈ L, l ∈ D.Kω ∧ D.rot l = D.rot g ∧ eps p l = eps p g := by
    obtain rfl | ⟨B, s, rfl⟩ := h
    exacts [⟨g, D.Kω_le_K hg, hg, rfl, rfl⟩, (s g hg).imp fun _ k => ⟨k.1, B.le_Kω k.1, k.2⟩]
  have m := mul_mem hg (inv_mem o)
  obtain ⟨v, x, a, b, c, d, fr, x1, k⟩ := Fld.exists_line (.inl rfl)
    (D.mem_K1.2 ⟨m, by simpa [r] using D.rot_mul_Kω m (D.K_le_F (D.Kω_le_K o))⟩) (by simp [e]) L hF
  exact ⟨v, x, a, b, c, d, by rwa [one_mul] at fr, x1, by simpa [mul_assoc] using mul_mem (inv_mem hl) k⟩
theorem Fld.exists_pairs {P : Place p → Prop} (hP : ∀ v, P v → P (D.c • v))
    (h : ∀ F, Bdd F → ∃ v, New F v ∧ Line D v ∧ D.Good v ∧ v.I ≤ L ∧ P v) (hF : Bdd F) (σ : Type) [Finite σ] :
    ∃ z : σ ⊕ σ → Place p, (∀ M, IsFld D M → L ≤ M → Lines D M z Sum.swap) ∧ ∀ i, D.Good (z i) ∧ New F (z i) ∧ P (z i) := by
  obtain ⟨y, inj, k⟩ := Fld.exists_family (fun v => v) h hF σ
  choose new line good unr k using k
  refine ⟨Sum.elim y fun i => D.c • y i, fun M hM le => ⟨Sum.forall.2 ⟨line, fun i => (line i).smul D.conjugation_mem_conjugationFixedField⟩,
    Sum.forall.2 ⟨fun i => (unr i).trans le, fun i => (Fld.nm_c_of_isFld hM).I_le.2 ((unr i).trans le)⟩, ?_,
    Sum.forall.2 ⟨fun _ => Place.mem_prime_self _ _, fun _ => Fld.cc hM _⟩⟩, Sum.forall.2 ⟨fun i => ⟨good i, new i, k i⟩,
    fun i => ⟨(D.good_smul D.c_mem_F).2 (good i), by simpa [New] using new i, hP _ (k i)⟩⟩⟩
  rintro (i | i) (j | j) h <;> obtain rfl := inj i j (by simpa using Fld.char_eq h)
  exacts [rfl, (not_inert hM.1.le_K (.inr (good i)) h).elim, (not_inert hM.1.le_K (.inr (good i)) (Fld.sy h)).elim, rfl]
theorem exists_new_split_hubs (h : IsLayer D L) (h' : IsLayer D L') (s : Step D L L') (hF : Bdd F) (σ : Type) [Finite σ] :
    ∃ z : σ ⊕ σ → Place p, (∀ M, IsFld D M → L' ≤ M → Lines D M z Sum.swap) ∧
      ∀ i, D.Good (z i) ∧ New F (z i) ∧ (z i).Split D.K L ∧ deg L L' (z i) = L'.toSubgroup.relIndex L := by
  refine Fld.exists_pairs (P := fun v => v.Split D.K L ∧ deg L L' v = L'.toSubgroup.relIndex L)
    (fun v => .imp ((Fld.nm_of_mem_Kc₂ D.conjugation_mem_conjugationFixedField).split (Fld.nm_c_of_isFld s.1)).2 ((Fld.nm_c_of_isFld s.1).deg (Fld.nm_c_of_isFld s.2)).trans) (fun F hF => ?_) hF σ
  suffices (L'.toSubgroup.relIndex L).Prime ∧ ∃ v x, Line D v ∧ D.Good v ∧ New F v ∧ v.I ≤ L' ∧ v.IsFrob D.K x ∧ x ∈ L ∧ x ∉ L' by
    obtain ⟨pr, v, x, a, b, c, d, fr, m, n⟩ := this
    exact ⟨v, c, a, b, d, fr.D_le L.isClosed (inf_le_left.trans (d.trans s.galois.le)) m,
      (pr.eq_one_or_self_of_dvd _ (Fld.deg_dvd s.galois v)).resolve_left fun e => n (Subgroup.relIndex_eq_one.1 e ⟨fr.mem_D, m⟩)⟩
  obtain ⟨rfl, rfl⟩ | e := s.degree
  · obtain ⟨v, x, a, b, c, d, fr, x1, -⟩ := Fld.exists_line (.inr rfl) (one_mem D.K1) (map_one _) D.Kω hF
    exact ⟨Fld.relIndex_Kω D ▸ Nat.prime_two, v, _, a, b, c, d, fr, fr.1, by simp [D.mem_Kω, (D.mem_Kω.1 (D.K1_le_Kω x1)).2]⟩
  have pr : (L'.toSubgroup.relIndex L).Prime := by rw [e]; exact Fact.out
  obtain ⟨g, hg, n⟩ := SetLike.not_le_iff_exists.1 (mt Subgroup.relIndex_eq_one.2 pr.ne_one)
  obtain ⟨v, x, a, b, c, d, fr, -, k⟩ := exists_good_line h' (Fld.sq_mem (D.setting_le_conjugationFixedField (s.1.1.le_K hg))) hF
  exact ⟨pr, v, x, a, b, c, d, fr, Place.Aux.mem (mul_mem hg hg) (s.galois.le k), fun hx =>
    n (Fld.of_sq s.galois (by rw [e]; exact D.p_odd) hg (Place.Aux.mem (H := L'.toSubgroup) hx (Place.Aux.sy k)))⟩
end ArtinSoluble.G
