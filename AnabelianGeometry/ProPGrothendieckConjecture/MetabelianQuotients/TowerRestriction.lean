import AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi)

section
variable {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

def towerRestrict (T : BranchedGaloisCover k G) (V : Subgroup G) (hV : IsOpen (V : Set G)) : BranchedGaloisCover k V where
  KK := T.KK
  af := T.af.comp V.subtype
  lin := ⟨fun f c => T.lin.1 f c, fun z => (T.lin.2 z).preimage continuous_subtype_val⟩
  inj := T.inj.comp Subtype.val_injective
  curveCondition := by
    rw [fx_comp_subtype_top]
    exact ((ga_holds₂ k G T).2.1 V hV).1
  ram := quo_ram (T := T) (q := MonoidHom.id V) (bf := T.af.comp V.subtype) (i := AlgHom.id k T.KK) Function.surjective_id
    (fun _ _ => rfl) (fun y => ⟨fun _ v hv => by rw [show v = 1 from hv]; simp, fun _ => ⟨y, rfl⟩⟩) hV continuous_id

variable {V : Subgroup G} (hV : IsOpen (V : Set G))

include hV in
theorem exists_finset_mulAut_restricts_to_open_subgroup (T : BranchedGaloisCover k G) : ∃ B0 : Finset T.KK, ∀ σ τ κ B, B0 ⊆ B → T.LiesOverWithActionFixing σ τ κ B → ∃ μ : MulAut V, ∀ v, (μ v).1 = κ v := by
  obtain ⟨B0, hB0⟩ := exists_finset_mem_openSubgroup_iff_fixes (ga_holds₂ k G) T hV
  refine ⟨B0, fun σ τ κ B hB o => ?_⟩
  have kV : ∀ d, κ d ∈ V ↔ d ∈ V := fun d => by
    rw [hB0, hB0]
    refine forall₂_congr fun z hz => ?_
    have e := o.2.2 z (hB hz)
    conv_lhs => rw [← e, ← o.2.1]
    exact τ.injective.eq_iff
  exact ⟨{ toFun := fun v => ⟨κ v, (kV _).2 v.2⟩
           invFun := fun v => ⟨κ.symm v, (kV _).1 (by simp)⟩
           left_inv := fun v => Subtype.ext (κ.symm_apply_apply _)
           right_inv := fun v => Subtype.ext (κ.apply_symm_apply _)
           map_mul' := fun x y => Subtype.ext (map_mul κ x.1 y.1) }, fun _ => rfl⟩

theorem Ov_towerRestrict (T : BranchedGaloisCover k G) {σ τ κ B} (B' : Finset T.KK) (hB : B' ⊆ B) (o : T.LiesOverWithActionFixing σ τ κ B) {μ : MulAut V} (hμ : ∀ v, (μ v).1 = κ v) :
    (towerRestrict T V hV).LiesOverWithActionFixing σ τ μ B' :=
  ⟨o.1, fun d z => (o.2.1 d.1 z).trans (congrArg (fun x => T.af x (τ z)) (hμ d).symm), fun z hz => o.2.2 z (hB hz)⟩

theorem st_towerRestrict (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [Algebra K k] {T T' : BranchedGaloisCover k G} (h : T.SmallAutomorphismsLiftToTowers p T' K (Tr p)) :
    (towerRestrict T V hV).SmallAutomorphismsLiftToTowers p (towerRestrict T' V hV) K (Tr p) := by
  classical
  intro (B : Finset T.KK) (B' : Finset T'.KK)
  obtain ⟨B0, h0⟩ := exists_finset_mulAut_restricts_to_open_subgroup hV T
  obtain ⟨c, hc⟩ := h (B ∪ B0) B'
  refine ⟨c, fun σ hσ => ?_⟩
  obtain ⟨τ, τ', κ, o, o', -⟩ := hc σ hσ
  obtain ⟨μ, hμ⟩ := h0 _ _ _ _ Finset.subset_union_right o
  exact ⟨τ, τ', μ, Ov_towerRestrict hV T B Finset.subset_union_left o hμ, Ov_towerRestrict hV T' B' (Finset.Subset.refl _) o' hμ, trivial⟩

omit [CharZero k] [IsAlgClosed k] in
theorem map_mem_adjoin_of_fixes_generators {KK : Type} [Field KK] [Algebra k KK] (s : Finset KK) (σ : k → k) (τ : RingAut KK)
    (h : ∀ c, τ (algebraMap k KK c) = algebraMap k KK (σ c)) (hs : ∀ z ∈ s, τ z = z) (z : KK) (hz : z ∈ adjoin k (s : Set KK)) :
    τ z ∈ adjoin k (s : Set KK) := by
  induction hz using IntermediateField.adjoin_induction with
  | mem x hx => rw [hs x hx]; exact subset_adjoin _ _ hx
  | algebraMap x => rw [h]; exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem exists_finset_mulAut_extends_from_towerRestrict (T : BranchedGaloisCover k G) : ∃ B0 : Finset T.KK, ∀ (σ : k ≃ k) (τ : RingAut T.KK) μ (B : Finset T.KK), B0 ⊆ B →
    (towerRestrict T V hV).LiesOverWithActionFixing σ τ μ B → ∃ κ : MulAut G, T.LiesOverWithActionFixing σ τ κ B ∧ ∀ v, (μ v).1 = κ v := by
  obtain ⟨n, hn⟩ := T.curveCondition
  obtain ⟨s, hs⟩ := gal_fg hn
  refine ⟨s, fun σ τ μ B hB o => ?_⟩
  have o1 : ∀ c, τ (algebraMap k T.KK c) = algebraMap k T.KK (σ c) := o.1
  have o2 : ∀ (d : V) (z : T.KK), τ (T.af d z) = T.af (μ d) (τ z) := o.2.1
  have o3 : ∀ z ∈ B, τ z = z := o.2.2
  obtain ⟨κ, hκ⟩ := (ga_holds₂ k G T).2.2.2 τ fun z => by
    rw [← hs]
    refine ⟨fun H => ?_, map_mem_adjoin_of_fixes_generators s σ τ o1 (fun z hz => o3 z (hB hz)) z⟩
    have := map_mem_adjoin_of_fixes_generators s σ.symm τ.symm (fun c => τ.injective (by rw [o1]; simp))
      (fun z hz => τ.injective (by rw [o3 z (hB hz)]; simp)) _ H
    simpa using this
  refine ⟨κ, ⟨o1, hκ, o3⟩, fun v => T.inj (RingEquiv.ext fun z => ?_)⟩
  obtain ⟨z, rfl⟩ := τ.surjective z
  rw [← o2, hκ]
end

section
variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {V : Subgroup G} (hV : IsOpen (V : Set G))

theorem weight_iff_towerRestrict (T : BranchedGaloisCover (Qb p) G) (w : G → ℂ_[p]) : HasWeightOneOn p T V w ↔ HasWeightOneOn p (towerRestrict T V hV) ⊤ fun v => w v.1 := by
  classical
  constructor
  · rintro ⟨h1, h2, B, h3⟩
    obtain ⟨B0, h0⟩ := exists_finset_mulAut_extends_from_towerRestrict hV T
    refine ⟨(continuousOn_iff_continuous_domRestrict.1 h1).continuousOn, fun v _ v' _ => h2 _ v.2 _ v'.2,
      (B ∪ B0 : Finset T.KK), fun σ τ μ o v _ => ?_⟩
    obtain ⟨κ, o', hκ⟩ := h0 σ.toEquiv τ μ _ Finset.subset_union_right o
    show w (μ v).1 = _
    rw [hκ]
    exact h3 σ τ κ ⟨o'.1, o'.2.1, fun z hz => o'.2.2 z (Finset.mem_union_left _ hz)⟩ _ v.2
  · rintro ⟨h1, h2, B : Finset T.KK, h3⟩
    obtain ⟨B0, h0⟩ := exists_finset_mulAut_restricts_to_open_subgroup hV T
    refine ⟨continuousOn_iff_continuous_domRestrict.2 (continuousOn_univ.1 h1), fun v hv v' hv' => h2 ⟨v, hv⟩ trivial ⟨v', hv'⟩ trivial,
      B ∪ B0, fun σ τ κ o v hv => ?_⟩
    obtain ⟨μ, hμ⟩ := h0 _ _ _ _ Finset.subset_union_right o
    have := h3 σ τ μ (Ov_towerRestrict hV T B Finset.subset_union_left o hμ) ⟨v, hv⟩ trivial
    rw [← hμ ⟨v, hv⟩]
    exact this
end
end ProPGrothendieck.MetabelianQuotients
