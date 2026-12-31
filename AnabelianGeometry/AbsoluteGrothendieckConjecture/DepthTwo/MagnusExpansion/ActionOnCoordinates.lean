import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.NoncommutativeSubstitution

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem mem_closed_subgroup_of_contains_free_basis {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (hidx : ∀ N : Subgroup F, IsOpen (N : Set F) → N.Normal → ∃ n : ℕ, N.index = p ^ n)
    {V : Subgroup F} (hV : IsOpen (V : Set F)) {d : ℕ} {g : Fin d → V} (hg : IsFreeProPBasis p V d g)
    (K : Subgroup V) (hK : IsClosed (K : Set V)) (hgK : ∀ i, g i ∈ K) (v : V) : v ∈ K := by
  classical
  have hle : Subgroup.closure (Set.range g) ≤ K := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hgK i
  have hd : v ∈ closure (Subgroup.closure (Set.range g) : Set V) := by
    rw [mem_closure_iff]
    intro W hW hvW
    set W' : Set F := Subtype.val '' W with hW'
    have hW'o : IsOpen W' := hV.isOpenMap_subtype_val W hW
    set u : F := (v : F) with hu
    have hU' : IsOpen ((fun w => u * w) ⁻¹' W') := hW'o.preimage (continuous_const_mul u)
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU'
      (by simp only [Set.mem_preimage, mul_one]; exact ⟨v, hvW, rfl⟩)
    set N' : Subgroup F := N.toOpenSubgroup.toSubgroup with hN'
    have : N'.Normal := N.isNormal'
    have hNo : IsOpen (N' : Set F) := N.toOpenSubgroup.isOpen'
    obtain ⟨n, hn⟩ := hidx N' hNo inferInstance
    have hcard : Nat.card (F ⧸ N') = p ^ n := hn
    have : Finite (F ⧸ N') :=
      Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    have hpg : IsPGroup p (F ⧸ N') := IsPGroup.of_card hcard
    set q : F →* F ⧸ N' := QuotientGroup.mk' N' with hqdef
    have hq : IsLocallyConstant (q : F → F ⧸ N') := by
      rw [IsLocallyConstant.iff_exists_open]
      intro a
      refine ⟨(fun w => a⁻¹ * w) ⁻¹' N', hNo.preimage (continuous_const_mul _), ?_, fun w hw => ?_⟩
      · simp [N'.one_mem]
      · exact (QuotientGroup.eq.2 hw).symm
    set φ : V →* F ⧸ N' := q.comp V.subtype with hφ
    have hφlc : IsLocallyConstant (φ : V → F ⧸ N') := by
      rw [MonoidHom.coe_comp]; exact hq.comp_continuous continuous_subtype_val
    set Q : Subgroup (F ⧸ N') := φ.range with hQ
    have hQp : IsPGroup p Q := hpg.to_subgroup Q
    set q' : V →* Q := φ.rangeRestrict with hq'
    have hq'lc : IsLocallyConstant (q' : V → Q) :=
      IsLocallyConstant.desc _ (Subtype.val : Q → F ⧸ N') hφlc Subtype.val_injective
    set K' : Subgroup Q := Subgroup.closure (Set.range fun i => q' (g i)) with hK'
    have hK'p : IsPGroup p K' := hQp.to_subgroup K'
    obtain ⟨f, hf, hfg⟩ := (hg K' hK'p fun i => ⟨q' (g i), Subgroup.subset_closure ⟨i, rfl⟩⟩).exists
    have hlc : IsLocallyConstant (K'.subtype.comp f : V → Q) := by
      rw [MonoidHom.coe_comp]; exact hf.comp _
    have hval : ∀ i, K'.subtype.comp f (g i) = q' (g i) := fun i => by
      show ((f (g i) : K') : Q) = q' (g i)
      rw [hfg i]
    have huniq : q' = K'.subtype.comp f :=
      (hg Q hQp fun i => q' (g i)).unique ⟨hq'lc, fun i => rfl⟩ ⟨hlc, hval⟩
    have hvK : q' v ∈ K' := by rw [huniq]; exact (f v).2
    have hvK' : q' v ∈ (Subgroup.closure (Set.range g)).map q' := by
      rw [MonoidHom.map_closure, ← Set.range_comp]
      exact hvK
    obtain ⟨w, hw, hwq⟩ := Subgroup.mem_map.1 hvK'
    have hφw : q (w : F) = q (v : F) := congrArg Subtype.val hwq
    have hmem : (v : F)⁻¹ * (w : F) ∈ N' := QuotientGroup.eq.1 hφw.symm
    have hWw : (w : F) ∈ W' := by
      have := hN hmem
      simpa [hu] using this
    obtain ⟨w0, hw0, hw0w⟩ := hWw
    have : w0 = w := Subtype.ext hw0w
    exact ⟨w, this ▸ hw0, hw⟩
  exact closure_minimal (fun w hw => hle hw) hK hd

def magnusImageSubOne {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] {g : ℕ} (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (μ : V → List (Fin (g * 2)) → ℤ_[p]) (σ : H0) :
    Fin (g * 2) → List (Fin (g * 2)) → ℤ_[p] :=
  fun i u => μ (ρ σ (surfaceBasisTop gen i : V)) u - wordSeriesOne u

open Classical in
def magnusActionMatrix (H0 : Subgroup (padicInertiaSubgroup p)) {V : Type} [Group V] {g : ℕ} (gen : Fin g × Fin 2 → V)
    (ρ : H0 →* MulAut V) (μ : V → List (Fin (g * 2)) → ℤ_[p]) (n : ℕ) :
    padicInertiaSubgroup p → Matrix (nonemptyWordLe (g * 2) n) (nonemptyWordLe (g * 2) n) ℤ_[p] :=
  fun σ => if hσ : σ ∈ H0 then
    Matrix.of fun w w' => wordSeriesProd (magnusImageSubOne p gen ρ μ ⟨σ, hσ⟩) w'.1 w.1 else 1

section Act

variable {p} {H0 : Subgroup (padicInertiaSubgroup p)} {V : Type} [Group V] [TopologicalSpace V]
  [IsTopologicalGroup V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] {g : ℕ}
  {gen : Fin g × Fin 2 → V} {ρ : H0 →* MulAut V} {μ : V → List (Fin (g * 2)) → ℤ_[p]}

theorem magnusImageSubOne_nil (hM : isMagnusSeries p gen μ) (σ : H0) (i : Fin (g * 2)) :
    magnusImageSubOne p gen ρ μ σ i [] = 0 := by
  simp [magnusImageSubOne, hM.2.1, wordSeriesOne]

theorem magnus_one_eq_wordSeriesOne (hM : isMagnusSeries p gen μ) : μ 1 = wordSeriesOne := by
  refine wordSeriesMul_left_cancel (hM.2.1 1) ?_
  rw [← hM.2.2.1, mul_one, wordSeriesMul_one]

end Act

theorem eventually_pow_dvd_sub_apply_one {G : Type} [Group G] [TopologicalSpace G] {H : Subgroup G}
    (hH : IsOpen (H : Set G)) (f : H → ℤ_[p]) (hf : Continuous f) (k : ℕ) :
    ∀ᶠ σ in 𝓝 (1 : G), ∀ hσ : σ ∈ H, (p : ℤ_[p]) ^ k ∣ f ⟨σ, hσ⟩ - f 1 := by
  have hr : ((p : ℝ) ^ (-(k : ℤ))) ≠ 0 :=
    zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  set O : Set H := f ⁻¹' Metric.closedBall (f 1) ((p : ℝ) ^ (-(k : ℤ))) with hO
  have hOo : IsOpen O := (IsUltrametricDist.isOpen_closedBall _ hr).preimage hf
  have h1 : (1 : H) ∈ O := Metric.mem_closedBall_self (by positivity)
  have hmem : Subtype.val '' O ∈ 𝓝 (1 : G) :=
    (hH.isOpenMap_subtype_val O hOo).mem_nhds ⟨1, h1, rfl⟩
  filter_upwards [hmem] with σ hσ' hσ
  obtain ⟨τ, hτ, hτσ⟩ := hσ'
  have e : (⟨σ, hσ⟩ : H) = τ := Subtype.ext hτσ.symm
  rw [e, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
  exact hτ

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
