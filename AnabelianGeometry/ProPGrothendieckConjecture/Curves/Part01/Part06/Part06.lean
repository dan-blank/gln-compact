import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part08
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.C (c4_lr c4_int c4_op c4_ad c4_res exists_localFieldPairCondition)
open AbsoluteGrothendieck.L0 (Qb)
theorem c4_grp {p : ℕ} [hp : Fact p.Prime] (Y : Su p) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (i : Y.Q →* G) (c : Continuous i) (j : Function.Injective i)
    (n : i.range.Normal) : ∃ U ∈ 𝓝 (1 : G), ∀ γ ∈ U, ∀ H : Subgroup G, IsClosed (H : Set G) → γ ∈ H → ∀ V ∈ 𝓝 (1 : G), ∃ k, ∃ δ ∈ H, δ ∈ Subgroup.centralizer (i.range : Set G) ∧ δ⁻¹ * γ ^ p ^ k ∈ V := by
  have em := (c.isClosedEmbedding j).isEmbedding
  have f : (RestrictedRamification.ContinuousCharactersModN p Y.Q).Finite := by
    have l : ∀ φ ∈ RestrictedRamification.ContinuousCharactersModN p Y.Q, IsLocallyConstant φ := fun φ h => (IsLocallyConstant.iff_exists_open _).2 fun x =>
      ⟨_, IsOpen.preimage (continuous_const_mul x⁻¹) h, by simp, fun y m => (φ.eq_iff.2 m :)⟩
    obtain ⟨s, hs⟩ := Y.sf.2.2
    refine Set.Finite.of_finite_image (f := fun φ (a : s) => φ a) (Set.toFinite _) fun φ a ψ b e => ?_
    let _ : TopologicalSpace (Multiplicative (ZMod p)) := ⊥
    have : DiscreteTopology (Multiplicative (ZMod p)) := ⟨rfl⟩
    exact DFunLike.coe_injective (Continuous.ext_on hs (l _ a).continuous (l _ b).continuous (φ.eqOn_closure fun y m => congrFun e ⟨y, m⟩))
  obtain ⟨O, o, e⟩ := em.isOpen_iff.1 (show IsOpen (⋂ φ ∈ RestrictedRamification.ContinuousCharactersModN p Y.Q, (φ.ker : Set Y.Q)) from f.isOpen_biInter fun φ h => h)
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o (map_one i ▸ e.ge (Set.mem_iInter₂.2 fun φ _ => one_mem _))
  choose a ha using fun (γ : G) q => n.conj_mem _ ⟨q, rfl⟩ γ
  have ac : ∀ γ, Continuous (a γ) := fun γ => em.continuous_iff.2 (by
    rw [show i ∘ a γ = _ from funext (ha γ)]; exact (continuous_const.mul c).mul continuous_const)
  refine ⟨U, U.isOpen.mem_nhds (one_mem U), fun γ m H h1 h2 V v => ?_⟩
  let z : Y.Q ≃ₜ* Y.Q := ⟨⟨⟨a γ, a γ⁻¹, fun q => j (by simp [ha, mul_assoc]), fun q => j (by simp [ha, mul_assoc])⟩, fun q r => j (by simp [ha, mul_assoc])⟩, ac γ, ac γ⁻¹⟩
  have zi : ∀ k q, i (z^[k] q) = γ ^ k * i q * (γ ^ k)⁻¹ := fun k q => by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', show i (z _) = _ from ha γ _, ih, pow_succ']; group
  have zc : ∀ φ ∈ RestrictedRamification.ContinuousCharactersModN p Y.Q, ∀ q, φ (z q) = φ q := fun φ h q => φ.eq_iff.2 (Set.mem_iInter₂.1 (e.le (show i _ ∈ O from u (by
    have := mul_mem (U.isNormal'.conj_mem' γ m (i q)) (inv_mem m)
    rw [map_mul, map_inv, show i (z q) = _ from ha γ q]
    simp only [mul_assoc] at this ⊢
    exact this))) φ h)
  obtain ⟨δ, d⟩ := exists_clusterPt_of_compactSpace (map (fun k : ℕ => γ ^ p ^ k) atTop)
  obtain ⟨k, b⟩ := (MapClusterPt.frequently d (p := fun g => δ⁻¹ * g ∈ V) ((continuous_const_mul δ⁻¹).continuousAt.preimage_mem_nhds (by simpa using v))).exists
  refine ⟨k, δ, h1.mem_of_mapClusterPt d (.of_forall fun _ => pow_mem h2 _), ?_, b⟩
  rintro _ ⟨q, rfl⟩
  by_contra t
  obtain ⟨W, w⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := (i q)⁻¹ * (δ * i q * δ⁻¹))) fun s =>
    t (by rw [← mul_inv_eq_iff_eq_mul.1 (inv_mul_eq_one.1 (Eq.symm s)).symm])
  obtain ⟨l, s⟩ := Y.pro (W.toOpenSubgroup.comap i c)
  have r := FreeQuotientUniqueCurveFinGen.A.map_iterate_prime_pow_eq_of_pGroup z zc l (Y.Q ⧸ W.toSubgroup.comap i) s (QuotientGroup.mk' (W.toSubgroup.comap i)) (by rw [QuotientGroup.ker_mk']; exact W.isOpen.preimage c)
  refine w ((W.toOpenSubgroup.isClosed.preimage (f := fun g => (i q)⁻¹ * (g * i q * g⁻¹)) (by fun_prop)).mem_of_mapClusterPt d ((eventually_ge_atTop l).mono fun k b => ?_)) rfl
  obtain ⟨b, s⟩ := pow_dvd_pow p b
  have : ∀ b q, QuotientGroup.mk' (W.toSubgroup.comap i) (z^[p ^ l * b] q) = QuotientGroup.mk' _ q := fun b q => by
    induction b with
    | zero => rfl
    | succ b ih => rw [mul_add_one, add_comm, Function.iterate_add_apply, r, ih]
  have := QuotientGroup.eq.1 (this b q).symm
  rwa [Subgroup.mem_comap, map_mul, map_inv, zi, ← s] at this
end ProPGrothendieck.CurveTowers.A.P
