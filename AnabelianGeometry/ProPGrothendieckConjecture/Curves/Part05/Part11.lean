import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part12
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.G
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
  (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
include vc in
theorem a5_p : v p < 1 := by
  rw [← map_natCast (algebraMap (Qb p) _), vc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
  exact Padic.norm_p_lt_one
include na vc
theorem a5_st (s0 : S0) (nd : F.KummerNormalForm) (st : ST) {V : Subgroup Y.Q} {d : Y.Q} (hV : IsOpen (V : Set Y.Q)) (h : d ∉ V) (hn : d ∈ Subgroup.normalizer (V : Set Y.Q)) (hd : d ^ p ∈ V)
    (hs : IsSmoothWithCoordinate v D (fx _ T.af (Subgroup.zpowers d ⊔ V)) x) : (∃ ζ G y, IsPrimitiveRoot ζ p ∧ G ∈ fx (Qb p) T.af (Subgroup.zpowers d ⊔ V) ∧ v G ≤ 1 ∧ y ^ p = 1 + (ζ - 1 : Qb p) ^ p • G ∧
      (fx (Qb p) T.af (Subgroup.zpowers d ⊔ V))⟮y⟯.restrictScalars (Qb p) = fx _ T.af V) ∨ ∀ a ∈ fx (Qb p) T.af V, a ≠ 0 → v (T.af d a - a) < v a := by
  obtain ⟨ζ, hζ, y, hy, y0, e⟩ := kummer_exists_primitiveRoot_eigenvector_af T hV hn hd h
  have hL : ∀ z, z ∈ fx _ T.af (Subgroup.zpowers d ⊔ V) ↔ T.af d z = z ∧ z ∈ fx _ T.af V := fun z => by
    rw [tower_mem_fixedField_iff T, tower_mem_fixedField_iff T]
    refine ⟨fun h => ⟨h d (Subgroup.mem_sup_left (Subgroup.mem_zpowers d)), fun c hc => h c (Subgroup.mem_sup_right hc)⟩, fun h c hc => ?_⟩
    exact (sup_le (Subgroup.zpowers_le.2 h.1) h.2 : _ ≤ (MulAction.stabilizer (RingAut T.KK) z).comap T.af) hc
  obtain ⟨g, hg, G, hG, η, e1, vG, hη⟩ := nd p T.KK v D _ Y.odd na vc x ζ hs hζ (y ^ p)
    ((hL _).2 ⟨by rw [map_pow, e, _root_.smul_pow, hζ.pow_eq_one, one_smul], pow_mem hy p⟩) (pow_ne_zero _ y0)
  have g0 : g ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e1, h, zero_pow hp.out.ne_zero, zero_mul])
  have e2 : (y / g) ^ p = 1 + η ^ p • G := by rw [div_pow, e1, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
  have e3 : T.af d (y / g) = ζ • (y / g) := by rw [map_div₀, e, ((hL g).1 hg).1, smul_div_assoc]
  have e4 := adjoin_eigenvector_eq_fixedField T hV hn hd hζ (div_mem hy ((hL g).1 hg).2) (div_ne_zero y0 g0) e3
  let σ : T.KK ≃ₐ[fx _ T.af (Subgroup.zpowers d ⊔ V)] T.KK := AlgEquiv.ofRingEquiv (f := T.af d) fun m => ((hL _).1 m.2).1
  rcases hη with rfl | ⟨h1, h2, h3⟩
  · exact .inl ⟨ζ, G, _, hζ, hG, vG, e2, e4⟩
  · have η0 : 0 < ‖η‖ := (norm_nonneg _).trans_lt h1
    obtain ⟨-, -, -, a2⟩ := st p T.KK v D _ Y.odd na vc ζ η G (y / g) (η⁻¹ • (y / g - 1)) σ _ _
      ⟨hζ, h1, h2, ((s0 p T.KK v D _ Y.odd na vc x hs).2 G hG).2.2 h3, e2, by rw [smul_inv_smul₀ (norm_pos_iff.1 η0), add_sub_cancel], e3⟩ e4.symm rfl
    exact .inr fun a ha a0 => lt_of_mul_lt_mul_right (a := ‖η‖) ((a2 a ha).2.1.trans_lt (by rw [mul_comm (v a)]; exact mul_lt_mul_of_pos_right h1 (v.pos a0))) η0.le
theorem exists_mem_abv_act_mul_eq {V : Subgroup Y.Q} (hV : IsOpen (V : Set Y.Q)) {d : Y.Q} (h : ∀ a ∈ fx (Qb p) T.af V, v (T.af d a) = v a) : ∃ c ∈ V, ∀ a, v (T.af (d * c) a) = v a := by
  have := tower_isGalois_fixedField_top T
  obtain ⟨R, r1, -⟩ := exists_valuationSubring_of_isNonarchimedean v na
  obtain ⟨τ, t1, t2⟩ := SenTheoryCharts.exists_fixing_smul_valuationSubring_eq (extendScalars (tower_fixedField_top_le T V)) R (R.comap (T.af d).toRingHom) fun a ha => by
    rw [ValuationSubring.mem_comap, r1, r1]
    exact (congrArg (· ≤ 1) (h a ha)).to_iff.symm
  obtain ⟨c, hc, e⟩ := ((towerGaloisCorrespondence_holds _ _ T).2.1 V hV).2.2 τ.toRingEquiv t1
  have k : ∀ a, v (T.af (d * c) a) ≤ 1 ↔ v a ≤ 1 := fun a => by
    rw [← r1, ← r1, ← ValuationSubring.smul_mem_pointwise_smul_iff (g := τ) (x := a), t2, map_mul, ← e]
    rfl
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  refine ⟨c, hc, a5_iso (T.af (d * c)).toRingHom (c := p) (Nat.cast_ne_zero.2 hp.out.ne_zero) (a5_p vc) (map_natCast _ p) fun a => ?_⟩
  by_cases a0 : a = 0
  · simp [a0]
  have := (k a⁻¹).not
  rwa [map_inv₀, map_inv₀, map_inv₀, not_le, not_le, one_lt_inv₀ (v.pos a0), one_lt_inv₀ (v.pos ((map_ne_zero _).2 a0))] at this
omit na vc in
theorem a5_ind (R : Subgroup Y.Q → Prop) (S : Set Y.Q) (top : R ⊤) (h : ∀ (V : Subgroup Y.Q) d, IsOpen (V : Set Y.Q) → S ⊆ V → d ∉ V → d ∈ Subgroup.normalizer (V : Set Y.Q) → d ^ p ∈ V →
    R (Subgroup.zpowers d ⊔ V) → R V) (V : Subgroup Y.Q) (hV : IsOpen (V : Set Y.Q)) (s : S ⊆ V) : R V := by
  induction hn : V.index using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    rcases (le_top (a := V)).eq_or_lt with rfl | hl
    · exact top
    obtain ⟨d, -, dV, dn, dp⟩ := exists_mem_normalizer_pow_mem_of_lt₂ Y ⊤ V hV hl
    have : Finite (Y.Q ⧸ V) := Subgroup.quotient_finite_of_isOpen _ hV
    have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have l : V < Subgroup.zpowers d ⊔ V := right_lt_sup.2 fun h => dV (h (Subgroup.mem_zpowers d))
    exact h V d hV s dV dn dp (ih _ (hn ▸ Subgroup.index_strictAnti l) _ (Subgroup.isOpen_mono l.le hV) (s.trans l.le) rfl)
end
end ProPGrothendieck.CurveTowers.G
