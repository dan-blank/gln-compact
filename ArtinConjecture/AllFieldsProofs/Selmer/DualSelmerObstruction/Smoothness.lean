import ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerObstruction.LocalConditions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TraceZeroAdjointModule
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

theorem locConst_of_isCont {R T X : Type} [CommRing R] [IsLocalRing R] [Finite R] [TopologicalSpace T] [AddCommGroup X]
    [Module R X] {h : T → X} (hc : IsCont R h) : IsLocallyConstant h := by
  obtain ⟨n, hn⟩ := (isArtinianRing_iff_isNilpotent_maximalIdeal R).1 inferInstance
  have hJ : Ring.jacobson R ≤ IsLocalRing.maximalIdeal R :=
    Ring.jacobson_le_of_isMaximal (IsLocalRing.maximalIdeal R)
  refine hc.isLocallyConstant (n := n) fun r hr x => ?_
  have : r ∈ IsLocalRing.maximalIdeal R ^ n := Ideal.pow_right_mono hJ n hr
  rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at this
  rw [this, zero_smul]

theorem eventually_right_inv {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {φ : G → X} (hφ : IsLocallyConstant φ) : ∀ᶠ u in nhds (1 : G), ∀ a : G, φ (a * u) = φ a := by
  have key := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : G))
    (P := fun u a => φ (a * u) = φ a) (fun a _ => by
      have h1 := (hφ.comp_continuous (continuous_snd.mul continuous_fst)).eventually_eq ((1 : G), a)
      have h2 := (hφ.comp_continuous continuous_snd).eventually_eq ((1 : G), a)
      filter_upwards [h1, h2] with z hz1 hz2
      simp only [Function.comp_apply, Pi.mul_apply] at hz1 hz2
      rw [hz1, hz2, mul_one])
  exact key.mono fun u hu a => hu a (Set.mem_univ a)

variable {p : ℕ}

theorem smoothOn_of_locConst {K : LimitField p} {H : Subgroup (𝔾 p)} (hH : IsClosed (H : Set (𝔾 p))) {X : Type}
    (f : ↥(K : Subgroup (𝔾 p)) → X) (hf : IsLocallyConstant fun g : H.subgroupOf (K : Subgroup (𝔾 p)) => f ↑g) :
    SmoothOn H f := by
  have hKc : IsClosed ((K : Subgroup (𝔾 p)) : Set (𝔾 p)) := K.isClosed
  have hT : IsClosed ((H.subgroupOf (K : Subgroup (𝔾 p)) : Subgroup _) : Set (K : Subgroup (𝔾 p))) :=
    hH.preimage continuous_subtype_val
  have : CompactSpace (K : Subgroup (𝔾 p)) := isCompact_iff_compactSpace.1 hKc.isCompact
  have : CompactSpace (H.subgroupOf (K : Subgroup (𝔾 p))) := isCompact_iff_compactSpace.1 hT.isCompact
  have hV := eventually_right_inv hf
  rw [Filter.Eventually, nhds_subtype, Filter.mem_comap] at hV
  obtain ⟨V1, hV1, hsub1⟩ := hV
  rw [nhds_subtype, Filter.mem_comap] at hV1
  obtain ⟨O, hO, hsub2⟩ := hV1
  obtain ⟨W, hWc, h1W, hWO⟩ := (isTopologicalBasis_isClopen).mem_nhds_iff.1 hO
  obtain ⟨U, hU⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one hWc h1W
  refine ⟨U, fun a u ha hu huU => ?_⟩
  have hmem : (⟨u, hu⟩ : H.subgroupOf (K : Subgroup (𝔾 p))) ∈ {x | ∀ a, (fun g : H.subgroupOf (K : Subgroup (𝔾 p)) => f ↑g) (a * x) = (fun g : H.subgroupOf (K : Subgroup (𝔾 p)) => f ↑g) a} := by
    apply hsub1
    show ((⟨u, hu⟩ : H.subgroupOf (K : Subgroup (𝔾 p))) : (K : Subgroup (𝔾 p))) ∈ V1
    apply hsub2
    exact hWO (hU huU)
  exact hmem ⟨a, ha⟩

variable [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {R : Type} [CommRing R] [IsLocalRing R] [Finite R]

theorem tt_smooth {S : F.Lev} {P : Sol F n R} (hP : IsSol S P) (hN : IsUnit ((n + 1 : ℕ) : R)) {f : F.G → F.G → Mat n R}
    {w : WildPrime F → F.G → Mat n R} {e : TamePrime F → Mat n R} (ho : IsLiftObstruction S (Base.of P) f w e) (i : LevelPrime S) :
    SmoothOn (pl i).D (tt P hN ho i) := by
  have hx : IsLocallyConstant P.x := locConst_of_isCont hP.rep.cont
  unfold tt
  split_ifs with hw
  · refine smoothOn_of_locConst (K := F.K) (Place.isClosed_D _) _ ?_
    have hwc : IsLocallyConstant fun g : Dec i.1 => w ⟨i.1, hw⟩ ↑g := locConst_of_isCont (ho.contW ⟨i.1, hw⟩)
    have hxs : IsLocallyConstant fun g : Dec i.1 => P.x ↑g := hx.comp_continuous continuous_subtype_val
    exact hwc.comp₂ hxs (fun A B => pr hN (A * (B * P.j ⟨i.1, hw⟩)⁻¹))
  · refine smoothOn_of_locConst (K := F.K) (Place.isClosed_D _) _ ?_
    obtain ⟨δη, hmc, -⟩ := Classical.choose_spec (ho.tame ⟨i.1, hw⟩ i.2)
    have hmc' : IsLocallyConstant fun g : Dec i.1 => (Classical.choose (ho.tame ⟨i.1, hw⟩ i.2)) ↑g := locConst_of_isCont hmc
    have hxs : IsLocallyConstant fun g : Dec i.1 => P.x (↑g)⁻¹ :=
      hx.comp_continuous (continuous_inv.comp continuous_subtype_val)
    exact hmc'.comp₂ hxs (fun A B => -pr hN (A * B))
