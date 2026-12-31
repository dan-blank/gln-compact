import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Steps.Part01

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Multiplicative Finset
open ProPGrothendieck.SO.U (IsUniversalNormHom)
variable {p : ℕ} {G A S S' M : Type} [Group G] [TopologicalSpace G] [AddCommGroup A] [TopologicalSpace A] [MulAction G S] [MulAction G S'] [AddCommGroup M] {O : Subgroup G}
def IsCoinducedCocycle (y : G → S → A) : Prop := (∀ q, Continuous (y · q)) ∧ ∀ g h q, y (g * h) q = y g q + y h (g⁻¹ • q)
variable (S) in
def IsSumOverFiniteGSet (f : G → A) : Prop := ∃ y : G → S → A, IsCoinducedCocycle y ∧ ∀ g, f g = ∑ᶠ q, y g q
def ka (σ : Sc O) (g : G) (q : G ⧸ O) : O := ⟨(σ.1 q)⁻¹ * g * σ.1 (g⁻¹ • q), by rw [mul_assoc]; exact QuotientGroup.eq.1 ((σ.2 q).trans ((g • σ).2 q).symm)⟩
omit [TopologicalSpace G] in
theorem sectionCocycle_mul₃ (σ : Sc O) (g h : G) (q) : ka σ (g * h) q = ka σ g q * ka σ h (g⁻¹ • q) := Subtype.ext (by simp [ka, mul_smul, mul_assoc])
omit [TopologicalSpace G] in
theorem inv_smul_mk_one_of_mem {o : G} (h : o ∈ O) : o⁻¹ • ((1 : G) : G ⧸ O) = (1 : G) := QuotientGroup.eq.2 (by simpa)
theorem continuous_sectionCocycle₂ [IsTopologicalGroup G] (o : IsOpen (O : Set G)) (σ : Sc O) (q) : Continuous (ka σ · q) :=
  have := QuotientGroup.discreteTopology o
  continuous_induced_rng.2 ((continuous_const.mul continuous_id).mul (continuous_apply_inv_smul continuous_id continuous_const q))
theorem IsCoinducedCocycle.tr [O.FiniteIndex] {y : G → G ⧸ O → A} (h : IsCoinducedCocycle y) {m : O →* Multiplicative A} (e : ∀ o : O, m o = ofAdd (y o (1 : G))) (g : G) : (m.transfer g).toAdd = ∑ᶠ q, y g q := by
  let := O.fintypeQuotientOfFiniteIndex
  let T : O.LeftTransversal := default
  have a : ∀ q, ((T.2.leftQuotientEquiv q : G) : G ⧸ O) = q := T.2.leftQuotientEquiv.symm_apply_apply
  have b : ∀ q, (T.2.leftQuotientEquiv q : G)⁻¹ • q = ((1 : G) : G ⧸ O) := fun q => by rw [inv_smul_eq_iff, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, a]
  rw [m.transfer_def T, leftTransversals.diff, toAdd_prod, finsum_eq_sum_of_fintype, ← add_left_inj (∑ q, y (T.2.leftQuotientEquiv q) q), ← sum_add_distrib,
    ← Equiv.sum_comp (toPerm g⁻¹) fun q => y (T.2.leftQuotientEquiv q) q, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [e, toAdd_ofAdd, ← b q, add_comm, ← h.2, mul_inv_cancel_left, smul_apply_eq_smul_apply_inv_smul]; exact h.2 _ _ _
variable [IsTopologicalGroup G]
theorem gc_of (o : IsOpen (O : Set G)) {m : O →* Multiplicative A} (c : Continuous m) (σ : Sc O) : IsCoinducedCocycle (fun g q => (m (ka σ g q)).toAdd) ∧ ∀ o : O, m o = m (ka σ o (1 : G)) :=
  ⟨⟨fun q => c.comp (continuous_sectionCocycle₂ o σ q), fun g h q => by simp only [sectionCocycle_mul₃, map_mul, toAdd_mul]⟩, fun a => by
    have : σ.1 (1 : G) ∈ O := by simpa using QuotientGroup.eq.1 (σ.2 (1 : G)).symm
    rw [show ka σ a (1 : G) = ⟨_, this⟩⁻¹ * a * ⟨_, this⟩ from Subtype.ext (by simp only [ka, inv_smul_mk_one_of_mem a.2]; rfl)]; simp⟩
omit [IsTopologicalGroup G] in
theorem IsSumOverFiniteGSet.map [ContinuousAdd A] [Finite S] [Finite S'] {f : G → A} (h : IsSumOverFiniteGSet S f) (φ : S → S') (e : ∀ (g : G) s, φ (g • s) = g • φ s) : IsSumOverFiniteGSet S' f := by
  classical
  have := Fintype.ofFinite S; have := Fintype.ofFinite S'
  obtain ⟨y, h, k⟩ := h
  refine ⟨fun g r => ∑ q with φ q = r, y g q, ⟨fun r => continuous_finset_sum _ fun q _ => h.1 q, fun g l r => ?_⟩, fun g => by simp only [k, finsum_eq_sum_of_fintype]; exact (sum_fiberwise univ φ _).symm⟩
  simp only [h.2, sum_add_distrib, add_right_inj]
  exact sum_equiv (toPerm g⁻¹) (by simp [e]) fun _ _ => rfl
def co (ρ : Representation ℤ O M) (σ : Sc O) : Representation ℤ G (G ⧸ O → M) where
  toFun g := LinearMap.pi fun q => ρ (ka σ g q) ∘ₗ .proj (g⁻¹ • q)
  map_one' := by ext1 f; ext q; simp [show ka σ 1 q = 1 from Subtype.ext (by simp [ka])]
  map_mul' g h := by ext1 f; ext q; simp [sectionCocycle_mul₃, mul_smul]
theorem co_z2 [CompactSpace G] (o : IsOpen (O : Set G)) {ρ : Representation ℤ O M} (h : IsSmoothPrimaryTorsion p ρ) (σ : Sc O) {c} (hc : Z2 ρ c) : IsSmoothPrimaryTorsion p (co ρ σ) ∧ Z2 (co ρ σ) (fun g h q => c (ka σ g q) (ka σ h (g⁻¹ • q))) ∧
    ∀ V, IsCoboundaryOn ⊤ (co ρ σ) (fun g h q => c (ka σ g q) (ka σ h (g⁻¹ • q))) V → ∃ v, IsCoboundaryOn ⊤ ρ c v := by
  have := O.quotient_finite_of_isOpen o
  have := QuotientGroup.discreteTopology o
  let : TopologicalSpace M := ⊥
  have : DiscreteTopology M := ⟨rfl⟩
  have s : σ.1 (1 : G) ∈ O := by simpa using QuotientGroup.eq.1 (σ.2 (1 : G)).symm
  refine ⟨fun f => ⟨((IsLocallyConstant.iff_continuous (co ρ σ · f)).2 (continuous_pi fun q => (h.lc (continuous_sectionCocycle₂ o σ q) ((IsLocallyConstant.iff_continuous _).2 (continuous_apply_inv_smul continuous_id continuous_const q))).continuous)).isOpen_fiber f, ?_⟩,
    ⟨(IsLocallyConstant.iff_continuous _).2 (continuous_pi fun q => hc.1.continuous.comp (((continuous_sectionCocycle₂ o σ q).comp continuous_fst).prodMk (continuous_apply_inv_smul continuous_fst ((continuous_pi (continuous_sectionCocycle₂ o σ)).comp continuous_snd) q))),
      fun g k l => funext fun q => by simpa [co, sectionCocycle_mul₃, mul_smul] using hc.2 _ _ _⟩, fun V hV => ?_⟩
  · choose n hn using fun q => (h (f q)).2
    obtain ⟨k, hk⟩ := Finite.bddAbove_range n
    refine ⟨k, funext fun q => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (hk ⟨q, rfl⟩)
    rw [Pi.smul_apply, pow_add, mul_nsmul, hn, nsmul_zero]; rfl
  obtain ⟨lV, cV⟩ := isCoboundaryOn_top_iff.1 hV
  have f : ∀ a : O, (σ.1 (1 : G) * a * (σ.1 (1 : G))⁻¹)⁻¹ • ((1 : G) : G ⧸ O) = (1 : G) := fun a => inv_smul_mk_one_of_mem (mul_mem (mul_mem s a.2) (inv_mem s))
  have k : ∀ a : O, ka σ (σ.1 (1 : G) * a * (σ.1 (1 : G))⁻¹) (1 : G) = a := fun a => Subtype.ext (by simp only [ka, f]; group)
  refine ⟨fun a => V (σ.1 (1 : G) * a * (σ.1 (1 : G))⁻¹) (1 : G), isCoboundaryOn_top_iff.2 ⟨(lV.comp (· (1 : G))).comp_continuous ((continuous_const.mul continuous_subtype_val).mul continuous_const), fun a b => ?_⟩⟩
  have := congrFun (cV (σ.1 (1 : G) * a * (σ.1 (1 : G))⁻¹) (σ.1 (1 : G) * b * (σ.1 (1 : G))⁻¹)) (1 : G)
  change c _ _ = _ + ρ _ (V _ _) - V _ _ at this
  rwa [f, k, k, conj_mul] at this
end ProPGrothendieck.SO.V
