import ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Avatar

noncomputable section
namespace ArtinSoluble.Z.PartialLFunctionIdentity
open Polynomial Filter Function Pointwise

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {G G₁ : Subgroup GQ} {χ ψ : GQ → ℂ_[p]} {π π' π₁ π₁' : Form} {S T : Set QPlace}
  {v : QPlace} {a φ φ₁ : GQ}

theorem exists_frob (π : Form) (v) : ∃ φ, IsFrob π.G v φ := by
  obtain ⟨m, d, -⟩ := LocalCoefficients.Loc.WeilGroupRankOne.weil.phi (PadicHeckeCharacter.pt π.K v)
  obtain ⟨n, h⟩ := (LocalCoefficients.Loc.WeilGroupRankOne.weil.mem _ _).1 m
  obtain rfl := d.symm.trans (LocalCoefficients.Loc.WeilGroupRankOne.weil.uniq _ _ _ h)
  exact ⟨_, C.Zeta.ArtinReciprocity.isFrob (F := π.K) h⟩

theorem resDeg_smul (h : ∀ g, a * g * a⁻¹ ∈ G₁ ↔ g ∈ G) (v) : resDeg G₁ (a • v) = resDeg G v := by
  let f := (MulAut.conj a).toMonoidHom
  have hf : Injective f := (MulAut.conj a).injective
  have m (H : Subgroup GQ) (g) : g ∈ H.map f ↔ a⁻¹ * g * a ∈ H := Subgroup.mem_map_equiv
  have hD : v.D.map f = (a • v).D := by ext; rw [m, QPlace.mem_D_smul]
  have hI : v.I.map f = (a • v).I := by ext; rw [m, QPlace.mem_I_smul]
  have hG : G.map f = G₁ := by ext; rw [m, ← h]; simp [mul_assoc]
  rw [resDeg, resDeg, ← Subgroup.relIndex_map_map_of_injective _ v.D hf, Subgroup.map_sup, Subgroup.map_inf _ _ _ hf, hD, hI, hG]

theorem frob_smul (h : ∀ g, a * g * a⁻¹ ∈ G₁ ↔ g ∈ G) : IsFrob G v φ → IsFrob G₁ (a • v) (a * φ * a⁻¹) := fun ⟨m, _, f, i⟩ =>
  ⟨(h φ).2 m, _, f.smul a, by rw [resDeg_smul h, conj_pow, QPlace.mem_I_smul]; simpa [mul_assoc] using i⟩

theorem char_pow (c : IsChar G S χ) (m : φ ∈ G) (n : ℕ) : χ (φ ^ n) = χ φ ^ n := by
  induction n with
  | zero => simp [c.2]
  | succ n ih => rw [pow_succ, c.3 _ (pow_mem m n) _ m, ih, pow_succ]

theorem char_frob (c : IsChar G S χ) (u : ∀ i ∈ G, i ∈ v.I → χ i = 1) (le : G₁ ≤ G) (f : IsFrob G v φ) (f₁ : IsFrob G₁ v φ₁) :
    χ φ₁ = χ φ ^ (resDeg G₁ v / resDeg G v) := by
  have : (v.I.subgroupOf v.D).Normal := ⟨fun _ h g => QPlace.conj_mem_I g.2 h⟩
  obtain ⟨x, hx⟩ := v.exists_isFrob
  lift x to v.D using hx.mem_D
  let q := QuotientGroup.mk' (v.I.subgroupOf v.D)
  have hq (a b) : q a = q b ↔ a.1⁻¹ * b.1 ∈ v.I := QuotientGroup.eq
  have key {φ n} : HasDeg v φ n → ∃ y : v.D, y.1 = φ ∧ q x ^ n = q y := fun ⟨y, hy, i⟩ =>
    ⟨⟨φ, by simpa using mul_mem (pow_mem hy.mem_D n) (v.I_le_D i)⟩, rfl, by
      rw [(hq x ⟨y, hy.mem_D⟩).2 (hx.isFrob_iff.1 hy), ← map_pow, hq]; exact i⟩
  have i : (φ ^ (resDeg G₁ v / resDeg G v))⁻¹ * φ₁ ∈ v.I := by
    obtain ⟨y, rfl, e⟩ := key f.2
    obtain ⟨z, rfl, e₁⟩ := key f₁.2
    rw [← Subgroup.coe_pow, ← hq, map_pow, ← e, ← pow_mul, Nat.mul_div_cancel' (resDeg_dvd le v), e₁]
  generalize resDeg G₁ v / resDeg G v = n at i
  have m := mul_mem (inv_mem (pow_mem f.1 n)) (le f₁.1)
  simpa [u _ m i, char_pow c f.1] using c.3 _ (pow_mem f.1 n) _ m

theorem ae_iff {P : QPlace → Prop} : (∀ᶠ v in almostAll, P v) ↔ ∃ n, ∀ v : QPlace, n ≤ v.char → P v := by
  simpa [almostAll, -eventually_comap] using (atTop_basis.comap QPlace.char).eventually_iff (q := P)

theorem ae_smul {P : QPlace → Prop} (h : ∀ᶠ v in almostAll, P v) : ∀ᶠ v in almostAll, ∀ g : GQ, P (g • v) :=
  ae_iff.2 ((ae_iff.1 h).imp fun _ h v le g => h _ (by simpa))

theorem isChar (t : π.IsTwist ι χ π') : IsChar π.G .univ χ := t.alg.elim fun _ h => h.1 ▸ h.2.char

theorem ae_unr (h : π.IsPadicAvatar ι χ) : ∀ᶠ v in almostAll, ∀ i ∈ π.G, i ∈ v.I → χ i = 1 := by
  filter_upwards [h.frob, (eventually_ne_atTop p).comap QPlace.char] with v f n
  obtain ⟨φ, hφ⟩ := exists_frob π v
  refine (h.loc n).1.1 (by_contra fun r => PadicHeckeCharacter.char_ne h.char hφ.1 ?_)
  simpa [Form.H, (h.loc n).2.2 r] using (f φ hφ).symm

theorem ae_val (t : π.IsTwist ι χ π') : ∀ᶠ v in almostAll, ∃ φ z, IsFrob π.G v φ ∧ χ φ = ι z := by
  obtain ⟨α, e, h⟩ := t.alg
  refine h.frob.mono fun v f => (exists_frob α v).imp fun φ hφ => ⟨-(α.euler (α.pl v)).coeff 1, e ▸ hφ, ?_⟩
  rw [map_neg, ← coeff_map, ← Form.H, f φ hφ]; simp [coeff_one]

theorem ae_euler (t : π.IsTwist ι χ π') :
    ∀ᶠ v in almostAll, ∀ φ z, IsFrob π.G v φ → χ φ = ι z → π'.euler (π'.pl v) = (π.euler (π.pl v)).comp (.C z * X) :=
  t.frob.mono fun v f φ z hφ e => Polynomial.map_injective ι ι.injective ((f φ hφ).trans (by simp [Polynomial.map_comp, e, Form.H]))

theorem ae_euler_up (t : π.IsTwist ι χ π') (t₁ : π₁.IsTwist ι χ π₁') (le : π₁.G ≤ π.G) : ∀ᶠ v in almostAll, ∀ φ z, IsFrob π.G v φ → χ φ = ι z →
    π₁'.euler (π₁'.pl v) = (π₁.euler (π₁.pl v)).comp (.C (z ^ (resDeg π₁.G v / resDeg π.G v)) * X) := by
  obtain ⟨α, g, h⟩ := t.alg
  filter_upwards [ae_euler t₁, ae_unr h] with v f u φ z hφ e
  obtain ⟨φ₁, f₁⟩ := exists_frob π₁ v
  exact f _ _ f₁ (by rw [char_frob (isChar t) (g ▸ u) le hφ f₁, e, map_pow])

theorem congr (t : π.IsTwist ι χ π') (e : Set.EqOn χ ψ π.G) : π.IsTwist ι ψ π' :=
  ⟨t.field, t.alg.imp fun _ ⟨g, a⟩ => ⟨g, a.rank, PadicHeckeCharacter.char_congr a.char (g ▸ e), a.frob.mono fun _ h φ f => e (g.le f.1) ▸ h φ f⟩,
    t.frob.mono fun _ h φ f => e f.1 ▸ h φ f⟩

theorem isConj (t : π.IsTwist ι χ π') (t₁ : π₁.IsTwist ι ψ π₁') (c : π.IsConj a π₁) (h : ∀ g ∈ π.G, ψ (a * g * a⁻¹) = χ g) : π'.IsConj a π₁' := by
  refine ⟨t.field ▸ t₁.field ▸ c.field, ?_⟩
  filter_upwards [ae_val t, ae_euler t, ae_smul (ae_euler t₁), c.frob] with v ⟨φ, z, f, e⟩ x y k
  rw [x φ z f e, y a _ z (frob_smul c.field f) ((h φ f.1).trans e), k]

theorem ofRoots_comp (a : Multiset ℂ) (z) : (ofRoots a).comp (.C z * X) = ofRoots (a.map (· * z)) := by
  simp [ofRoots, multiset_prod_comp, mul_assoc]

theorem isBC (t : π.IsTwist ι χ π') (t₁ : π₁.IsTwist ι χ π₁') (c : π.IsBC π₁) : π'.IsBC π₁' := by
  refine ⟨t.field ▸ t₁.field ▸ c.le, ?_⟩
  filter_upwards [ae_val t, ae_euler t, ae_euler_up t t₁ c.le, c.frob] with v ⟨φ, z, f, e⟩ x y ⟨a, k, k₁⟩
  rw [x φ z f e, y φ z f e, k, k₁, ofRoots_comp, ofRoots_comp, t.field, t₁.field]
  exact ⟨_, rfl, by simp [mul_pow]⟩

theorem place_eq_iff_exists_smul₃ {w} : π.pl v = π.pl w ↔ ∃ g ∈ π.G, g • v = w := C.Zeta.place_eq_iff_exists_smul π.K

theorem wt_mul (g) (h : a ∈ π.G) : π.wt (g * a) = π.wt g :=
  congrArg π.weights (RingHom.ext fun z => congrArg (fun z => Qb.toC (g z)) (h z))

theorem card_wt (π : Form) (g) : (π.wt g).card = π.N := by
  obtain ⟨P, h⟩ := π.exists_isCusp
  have this (σ) : (P.inf σ).card = π.f.n := UnitaryWhittaker.Im.card_inf P σ
  simp only [h.inf, Multiset.card_map] at this
  exact this _

theorem bracket_eq {F} (h : π.IsBracket S T F) : π.bracket S T = F := by
  obtain ⟨d, c, a⟩ : π.IsBracket S T (π.bracket S T) := Classical.epsilon_spec ⟨F, h⟩
  obtain ⟨d', c', b⟩ := h
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := ((max c c' + 1 : ℝ) : ℂ)) (fun _ _ => d.analyticAt _) (fun _ _ => d'.analyticAt _) ?_
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (lt_add_one (max c c')))] with s hs
  obtain ⟨L, h, e⟩ := a s (max_lt_iff.1 hs).1
  obtain ⟨L', h', e'⟩ := b s (max_lt_iff.1 hs).2
  rw [e, e', h.unique h']

theorem q_eq (π : Form) (w : RamanujanSelberg.Pl π.K) : (LocalCorrespondence.lf w).q = w.asIdeal.absNorm :=
  (C.Zeta.TateFactors.localField_q_eq (WeilDeligneTheory.ptV π.K w)).trans (LocalCoefficients.Loc.WeilGroupRankOne.weil.phi _).2.2.2

theorem residueCard_place_eq_char_pow_resDeg (π : Form) (v) : (LocalCorrespondence.lf (π.pl v)).q = v.char ^ resDeg π.G v := (q_eq π _).trans (C.Zeta.FunctionalEquation₂.absNorm_eq (F := π.K) (v := v))

theorem isBracket_insert {F} (h : π.IsBracket S T F) (hS : IsFinitePlaceSet π.G S) (hv : v ∉ S) (z : (π.euler (π.pl v)).coeff 0 = 1) :
    π.IsBracket (S ∪ primeOf π.G v) T fun s => (π.euler (π.pl v)).eval (((LocalCorrespondence.lf (π.pl v)).q : ℂ) ^ (-s)) * F s := by
  classical
  obtain ⟨d, c, h⟩ := h
  have e : π.pl '' primeOf π.G v = {π.pl v} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨v, place_eq_iff_exists_smul₃.1 rfl, rfl⟩, Set.forall_mem_image.2 fun _ m => (place_eq_iff_exists_smul₃.2 m).symm⟩
  have n : π.pl v ∉ π.pl '' S := fun ⟨w, m, q⟩ => (place_eq_iff_exists_smul₃.1 q).elim fun g k => hv (k.2 ▸ hS.stable g k.1 w m)
  rw [Form.IsBracket, Set.image_union, e]
  generalize π.pl v = u, π.pl '' S = U at n h z
  have q : (1 : ℝ) < (LocalCorrespondence.lf u).q := q_eq π u ▸ C.Zeta.TateFactors.one_lt_abs u
  have q0 : 0 < (LocalCorrespondence.lf u).q := Nat.cast_pos.1 (one_pos.trans q)
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 ((π.euler u).continuousAt.eventually_ne (x := 0) (y := 0) (by simp [← coeff_zero_eq_eval_zero, z]))
  refine ⟨((π.euler u).differentiable.comp (differentiable_neg.const_cpow (.inl (Nat.cast_ne_zero.2 q0.ne')))).mul d,
    max c (-Real.logb (LocalCorrespondence.lf u).q r), fun s hs => ?_⟩
  obtain ⟨L, hL, e⟩ := h s (max_lt_iff.1 hs).1
  let f (w) := (π.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s))
  have ne : f u ≠ 0 := hr (by
    rw [dist_zero_right, Complex.norm_natCast_cpow_of_pos q0, ← Real.lt_logb_iff_rpow_lt q r0]; exact neg_lt.1 (max_lt_iff.1 hs).2)
  refine ⟨f u * L, (hasProd_subtype_iff_mulIndicator (f := f⁻¹) (s := (U ∪ {u})ᶜ)).2 (((hasProd_ite_eq u (f u)).mul
    ((hasProd_subtype_iff_mulIndicator (f := f⁻¹) (s := Uᶜ)).1 hL)).congr_fun fun w => ?_), by rw [e, mul_assoc]⟩
  by_cases k : w = u <;> simp [Set.mulIndicator, k, n, ne]

theorem finite_of_zero {B : Base p} (h : C.IsAlg B G χ 0) : ∃ n, 0 < n ∧ ∀ g ∈ G, χ g ^ n = 1 := by
  obtain ⟨F, _, rfl⟩ := C.Zeta.exists_field (PadicHeckeCharacter.isAlg_iff.1 h).1
  obtain ⟨η, κ, v, al, e⟩ := C.Zeta.TateFactors.exists_hecke h
  have z (τ) : κ τ = 0 := by
    let _ := τ.toAlgebra
    let _ := Qb.toC.toAlgebra
    have : IsScalarTower ℚ Qb ℂ := .of_algebraMap_eq' (Subsingleton.elim _ _)
    let j : Qb →ₐ[F] ℂ := IsAlgClosed.lift
    let i : Qb →ₐ[ℚ] ℂ := ⟨j.toRingHom, by simp⟩
    exact (congrArg κ (RingHom.ext fun x => ((i.restrictNormal_commutes Qb x).trans (j.commutes x)).symm)).trans (e (i.restrictNormal' Qb))
  obtain ⟨n, n0, hn⟩ := AutomorphicRepresentationsGL.fin_order (η.mul η) fun a => (map_mul η.χ (a, 1) (a, 1)).symm.trans
    ((al _ (mul_one _) fun w => mul_self_pos.2 (a.1 w).ne_zero).trans (by simp [z]))
  have w := (v.mul v).zpow n
  have o : IsPadicAvatar₂ B.ι ((η.mul η).pow n) 1 := ⟨(IsPadicAvatar₂.one (ι := B.ι) (K := F)).char, fun _ _ _ => by
    rw [C.Zeta.TateFactors.loc_pow, zpow_natCast, AutomorphicRepresentationsGL.Hecke.loc_apply, hn]; simp⟩
  exact ⟨2 * n, by omega, fun g m => by simpa [pow_mul, sq] using w.eqOn o g m⟩

end ArtinSoluble.Z.PartialLFunctionIdentity
