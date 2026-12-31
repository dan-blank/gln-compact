import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Lemmas
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Part24
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part25

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
open ProPGrothendieck.CurveTowers.C (egD)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {Y : ProPGrothendieck.CurveTowers.T.L.Su p} {T : LocalGaloisTower (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x s : T.KK} {ζ : ℕ → Qb p} {W W' W'' : ResidueDisc₂ T.KK}
  {σ σ' : RingAut T.KK} {z z' z'' : T.KK → ℂ_[p]} {N : Subgroup (RingAut T.KK)}
theorem comp_action_comp_action (z : T.KK → ℂ_[p]) (d d' : Y.Q) : (z ∘ T.af d) ∘ T.af d' = z ∘ T.af (d * d') := by rw [map_mul]; rfl
theorem comp_action_one (z : T.KK → ℂ_[p]) : z ∘ T.af 1 = z := by rw [map_one]; rfl
theorem action_mem_localDiscRegularFunctions (k : IsUnbranchedDiscParameter₂ T v D W s) (d : Y.Q) {a} (h : a ∈ LocalDiscRegularFunctions T W) : T.af d a ∈ LocalDiscRegularFunctions T W := by
  obtain ⟨c, n, i⟩ := h
  refine ⟨c, n, ?_⟩
  rw [Algebra.smul_def, ← T.lin.1 d, ← map_mul, ← Algebra.smul_def]
  exact i.map_of_comp_eq (RingHom.id _) (T.af d).toRingHom (RingHom.ext fun y => ((section12_lemma24 T _).1 (k.1.mL y.2) d).symm)
theorem discPoint_moves_mul (e : σ '' LocalDiscRegularFunctions T W = LocalDiscRegularFunctions T W') (a : MovesLocalPointTo T W σ z z') (b : MovesLocalPointTo T W' σ' z' z'') : MovesLocalPointTo T W (σ' * σ) z z'' :=
  let ⟨g, a1, a2⟩ := a; let ⟨g', b1, b2⟩ := b
  ⟨g' * g, fun c => (congrArg σ' (a1 c)).trans (b1 _), fun y m => (b2 _ (e.le ⟨y, m, rfl⟩)).trans (by rw [a2 y m]; exact (mul_smul g' g (z y)).symm)⟩
theorem discPoint_moves_inv (e : σ '' LocalDiscRegularFunctions T W = LocalDiscRegularFunctions T W') (a : MovesLocalPointTo T W σ z z') : MovesLocalPointTo T W' σ⁻¹ z' z := by
  obtain ⟨g, a1, a2⟩ := a
  refine ⟨g⁻¹, fun c => σ.symm_apply_eq.2 ((a1 _).trans (congrArg _ (g.apply_symm_apply c))).symm, fun y m => ?_⟩
  obtain ⟨y, o, rfl⟩ := e.ge m
  rw [a2 y o]
  exact (congrArg z (σ.symm_apply_apply y)).trans (inv_smul_smul g (z y)).symm
theorem discPoint_moves_comp_action (k : IsUnbranchedDiscParameter₂ T v D W s) (h : σ ∈ LocalTowerAutomorphisms T v N) (d : Y.Q) (a : MovesLocalPointTo T W σ z z') : MovesLocalPointTo T W σ (z ∘ T.af d) (z' ∘ T.af d) :=
  let ⟨g, a1, a2⟩ := a
  ⟨g, a1, fun y m => (congrArg z' (DFunLike.congr_fun (h.2.1 d).eq y).symm).trans (a2 _ (action_mem_localDiscRegularFunctions k d m))⟩
theorem isLocalSimpleZero_comp_action {O : Subgroup Y.Q} {l : O →* Multiplicative ℤ_[p]} (G : IsSmoothWithCoordinate v D (fx _ T.af ⊤) x) (h : IsLocalSimpleZero T v D ζ W s l z) {d} (m : d ∈ O) (n : IsLocalDiscPoint T W (z ∘ T.af d)) : IsLocalSimpleZero T v D ζ W s l (z ∘ T.af d) := by
  obtain ⟨a, -, c, δ, e, r, f⟩ := h
  have k := section12_lemma6 T D (fun a o => (G.2.2.2.2 a o).1) d
  refine ⟨a, n, fun y r o => ?_, δ, e, r, fun y => ⟨(f y).1, fun o => ?_⟩⟩
  · rw [Function.comp, (section12_lemma19 T _ _).1 o.2.1 d m]
    exact c y r o
  · rw [Function.comp, map_div₀, ← k, ← k, (section12_lemma19 T _ _).1 o.2.1 d m, (section12_lemma24 T _).1 (a.1.mL a.1.sA)]
    exact (f y).2 o
variable (v N W W' z z') in
def egR (O : Subgroup Y.Q) : Prop := ∃ σ ∈ LocalTowerAutomorphisms T v N, ∃ κ : O, σ '' LocalDiscRegularFunctions T W = LocalDiscRegularFunctions T W' ∧ MovesLocalPointTo T W σ z (z' ∘ T.af κ)
theorem isOpen_level_subgroup_of_continuous {τ : Y.Q →* Multiplicative ℤ_[p]} (c : Continuous (τ.comp (⊤ : Subgroup _).subtype)) (b : ℕ) : IsOpen (CyclicTowerLevel₂ τ b : Set Y.Q) := by
  have : IsOpen (Ideal.span {(p : ℤ_[p]) ^ b} : Set ℤ_[p]) := by
    convert IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (r := (p : ℝ) ^ (-b : ℤ)) (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    ext y
    rw [mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow]
    rfl
  exact this.preimage (c.comp (continuous_id.subtype_mk fun _ => trivial))
theorem exists_nontrivial_zmod_character_le_ker {K : Type} [Group K] (f : K →* Y.Q) (V : OpenNormalSubgroup Y.Q) (M : Subgroup K)
    (h : V.toSubgroup.comap f ≤ M) (n : M ≠ ⊤) : ∃ l : K →* Multiplicative (ZMod p), M ≤ l.ker ∧ l.ker ≠ ⊤ := by
  obtain ⟨e, he⟩ := Y.pro V.toOpenSubgroup
  let φ := ((QuotientGroup.mk' V.toSubgroup).comp f).rangeRestrict
  have k : φ.ker ≤ M := by
    rwa [MonoidHom.ker_rangeRestrict, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  obtain ⟨ψ, a, b⟩ := HyperbolicCurves.gr_char (((IsPGroup.of_card (G := Y.Q ⧸ V.toSubgroup) he)).to_subgroup _) (K := M.map φ) fun o => n (by
    rw [← Subgroup.comap_map_eq_self k, o, Subgroup.comap_top])
  refine ⟨ψ.comp φ, Subgroup.map_le_iff_le_comap.1 a, fun o => b (top_unique fun x _ => ?_)⟩
  obtain ⟨y, rfl⟩ := MonoidHom.rangeRestrict_surjective _ x
  exact o.ge (Subgroup.mem_top y)
end
end ProPGrothendieck.CurveTowers.T.L
