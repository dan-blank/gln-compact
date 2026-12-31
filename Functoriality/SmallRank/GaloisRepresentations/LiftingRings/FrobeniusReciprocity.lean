import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.CharacterTwistStatement
section

namespace LiftingRingComputation

open Representation

universe u

variable {C G V : Type u} [Field C] [Group G] [AddCommGroup V] [Module C V]

theorem irr_iff (ρ : Representation C G V) : ρ.IsIrreducible ↔ (∃ v : V, v ≠ 0) ∧
    ∀ U : Submodule C V, (∀ g, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤ := by
  constructor
  · intro h
    refine ⟨?_, fun U hU => ?_⟩
    · by_contra hc
      push Not at hc
      refine (bot_ne_top (α := Subrepresentation ρ)) (Subrepresentation.ext ?_)
      ext v
      simp [hc v]
    · rcases eq_bot_or_eq_top (⟨U, fun g v hv => hU g v hv⟩ : Subrepresentation ρ) with h | h
      · exact Or.inl (congrArg Subrepresentation.toSubmodule h)
      · exact Or.inr (congrArg Subrepresentation.toSubmodule h)
  · rintro ⟨⟨v, hv⟩, h⟩
    have : Nontrivial (Subrepresentation ρ) := ⟨⊥, ⊤, fun h => hv (by
      have h1 : (⊥ : Submodule C V) = ⊤ := congrArg Subrepresentation.toSubmodule h
      have : v ∈ (⊥ : Submodule C V) := by rw [h1]; trivial
      simpa using this)⟩
    refine ⟨fun U => ?_⟩
    rcases h U.toSubmodule (fun g v hv => U.apply_mem_toSubmodule g hv) with h | h
    · exact Or.inl (Subrepresentation.ext h)
    · exact Or.inr (Subrepresentation.ext h)

theorem eig_mem {ι X : Type*} (T : X → V →ₗ[C] V) (χ : ι → X → C)
    (hd : ∀ i j, i ≠ j → ∃ x, χ i x ≠ χ j x) (U : Submodule C V) (hU : ∀ x, ∀ v ∈ U, T x v ∈ U)
    (s : Finset ι) : ∀ b : ι → V, (∀ i x, T x (b i) = χ i x • b i) → ∑ i ∈ s, b i ∈ U →
      ∀ i ∈ s, b i ∈ U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    intro b hb hs
    have key : ∀ i ∈ s, b i ∈ U := by
      intro i hi
      obtain ⟨x, hx⟩ := hd i j (fun h => hj (h ▸ hi))
      have h1 : ∑ k ∈ s, (χ k x - χ j x) • b k ∈ U := by
        have := U.sub_mem (hU x _ hs) (U.smul_mem (χ j x) hs)
        rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hj] at this
        simpa [hb, sub_smul] using this
      have h2 := ih (fun k => (χ k x - χ j x) • b k)
        (fun k y => by rw [map_smul, hb, smul_comm]) h1 i hi
      exact (U.smul_mem_iff (sub_ne_zero.2 hx)).1 h2
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [Finset.sum_insert hj] at hs
      exact (U.add_mem_iff_left (U.sum_mem key)).1 hs
    · exact key i hi

noncomputable def tr (ρ : Representation C G V) (H : Subgroup G) (v : V) (q : G ⧸ H) : V :=
  ρ q.out v

theorem app_ne {ρ : Representation C G V} {v : V} (hv : v ≠ 0) (g : G) : ρ g v ≠ 0 := fun h =>
  hv (by have := congrArg (ρ g⁻¹) h; simpa using this)

section Eig
variable {ρ : Representation C G V} {I H : Subgroup G} [hI : I.Normal] {v : V} {ψ : G → C}

theorem eig_tr (he : ∀ a ∈ I, ρ a v = ψ a • v) (w : G) (a : I) :
    ρ a (ρ w v) = ψ (w⁻¹ * a * w) • ρ w v := by
  have := he _ (hI.conj_mem' _ a.2 w)
  rw [← map_smul, ← this, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
  congr 2; group

theorem eig_dist (hd : ∀ w ∉ H, ∃ a ∈ I, ψ a ≠ ψ (w * a * w⁻¹)) (q q' : G ⧸ H) (h : q ≠ q') :
    ∃ a : I, ψ (q.out⁻¹ * a * q.out) ≠ ψ (q'.out⁻¹ * a * q'.out) := by
  obtain ⟨a, ha, hne⟩ := hd (q'.out⁻¹ * q.out) (fun hm => h (by
    rw [← q.out_eq', ← q'.out_eq']; exact (QuotientGroup.eq.2 hm).symm))
  refine ⟨⟨q.out * a * q.out⁻¹, hI.conj_mem _ ha _⟩, ?_⟩
  convert hne using 2 <;> group

theorem tr_mem (he : ∀ a ∈ I, ρ a v = ψ a • v) (hd : ∀ w ∉ H, ∃ a ∈ I, ψ a ≠ ψ (w * a * w⁻¹))
    (U : Submodule C V) (hU : ∀ a ∈ I, ∀ v ∈ U, ρ a v ∈ U) (s : Finset (G ⧸ H)) (c : G ⧸ H → C)
    (hs : ∑ q ∈ s, c q • tr ρ H v q ∈ U) : ∀ q ∈ s, c q • tr ρ H v q ∈ U :=
  eig_mem (fun a : I => ρ a) (fun (q : G ⧸ H) (a : I) => ψ (q.out⁻¹ * a * q.out)) (eig_dist hd) U
    (fun a => hU a a.2) s _ (fun q a => by
      rw [map_smul, tr, eig_tr he, smul_comm]) hs

theorem linearIndependent_translates_of_distinct_characters (hv : v ≠ 0) (he : ∀ a ∈ I, ρ a v = ψ a • v)
    (hd : ∀ w ∉ H, ∃ a ∈ I, ψ a ≠ ψ (w * a * w⁻¹)) : LinearIndependent C (tr ρ H v) := by
  rw [linearIndependent_iff']
  intro s c hs q hq
  have := tr_mem he hd ⊥ (by simp) s c (by simp [hs]) q hq
  rw [Submodule.mem_bot, smul_eq_zero] at this
  exact this.resolve_right (app_ne hv _)

theorem exists_basis (hv : v ≠ 0) (he : ∀ a ∈ I, ρ a v = ψ a • v)
    (hd : ∀ w ∉ H, ∃ a ∈ I, ψ a ≠ ψ (w * a * w⁻¹)) (h0 : H.index ≠ 0)
    (hV : Module.finrank C V = H.index) :
    ∃ b : Module.Basis (G ⧸ H) C V, ∀ q, b q = tr ρ H v q := by
  have : H.FiniteIndex := ⟨h0⟩
  have := Fintype.ofFinite (G ⧸ H)
  have hc : Fintype.card (G ⧸ H) = Module.finrank C V := by
    rw [hV, Subgroup.index, Nat.card_eq_fintype_card]
  exact ⟨basisOfLinearIndependentOfCardEqFinrank (linearIndependent_translates_of_distinct_characters hv he hd) hc, fun q => by simp⟩

end Eig

section Ind
variable {H : Subgroup G} (θ : H →* Cˣ)

open Classical in
noncomputable def subgroupCharacterZeroExt (g : G) : C := if h : g ∈ H then θ ⟨g, h⟩ else 0

theorem subgroupCharacterZeroExt_coe (h : H) : subgroupCharacterZeroExt θ h = θ h := by simp [subgroupCharacterZeroExt]

theorem subgroupCharacterZeroExt_mul_left (h : H) (g : G) : subgroupCharacterZeroExt θ (h * g) = θ h * subgroupCharacterZeroExt θ g := by
  unfold subgroupCharacterZeroExt
  by_cases hg : g ∈ H
  · rw [dif_pos hg, dif_pos (H.mul_mem h.2 hg), ← Units.val_mul, ← map_mul]; rfl
  · rw [dif_neg hg, dif_neg (by simpa [H.mul_mem_cancel_left h.2] using hg), mul_zero]

theorem subgroupCharacterZeroExt_mul_right (h : H) (g : G) : subgroupCharacterZeroExt θ (g * h) = θ h * subgroupCharacterZeroExt θ g := by
  unfold subgroupCharacterZeroExt
  by_cases hg : g ∈ H
  · rw [dif_pos hg, dif_pos (H.mul_mem hg h.2), mul_comm, ← Units.val_mul, ← map_mul]; rfl
  · rw [dif_neg hg, dif_neg (by simpa [H.mul_mem_cancel_right h.2] using hg), mul_zero]

theorem mem_ind (f : G → C) : f ∈ coindV H.subtype (characterRep θ) ↔
    ∀ (h : H) g, f (h * g) = θ h * f g := by
  simp [mem_coindV, characterRep, twist]

theorem ind_apply (g : G) (f : coindV H.subtype (characterRep θ)) (x : G) :
    (Ind H θ g f).1 x = f.1 (x * g) := rfl

theorem ind_dim (h0 : H.index ≠ 0) : Module.Finite C (coindV H.subtype (characterRep θ)) ∧
    Module.finrank C (coindV H.subtype (characterRep θ)) ≤ H.index := by
  have : H.FiniteIndex := ⟨h0⟩
  have := Fintype.ofFinite (G ⧸ H)
  let l : coindV H.subtype (characterRep θ) →ₗ[C] (G ⧸ H → C) :=
    (LinearMap.funLeft C C (fun q : G ⧸ H => q.out⁻¹)).comp (Submodule.subtype _)
  have hl : Function.Injective l := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    ext g
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
    have h1 : f.1 (QuotientGroup.mk g⁻¹ : G ⧸ H).out⁻¹ = 0 := congrFun hf _
    have h2 := (mem_ind θ _).1 f.2 h (QuotientGroup.mk g⁻¹ : G ⧸ H).out⁻¹
    rw [h1, hh] at h2
    simpa using h2
  refine ⟨Module.Finite.of_injective l hl, ?_⟩
  simpa [Subgroup.index] using LinearMap.finrank_le_finrank_of_injective hl

theorem equiv_ind {ρ : Representation C G V} (hρ : ρ.IsIrreducible) {v : V}
    (he : ∀ h : H, ρ h v = (θ h : C) • v) (b : Module.Basis (G ⧸ H) C V)
    (hb : ∀ q, b q = tr ρ H v q) (h0 : H.index ≠ 0) : Nonempty (ρ.Equiv (Ind H θ)) := by
  have : H.FiniteIndex := ⟨h0⟩
  have := Fintype.ofFinite (G ⧸ H)
  let l : V →ₗ[C] C := b.constr C (fun q => subgroupCharacterZeroExt θ q.out)
  have hl : ∀ g, l (ρ g v) = subgroupCharacterZeroExt θ g := by
    intro g
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    have h1 : l (b (QuotientGroup.mk g)) = subgroupCharacterZeroExt θ (g * h) := by
      rw [← hh]; exact b.constr_basis C _ _
    rw [hb, tr, hh, map_mul, Module.End.mul_apply, he, map_smul, map_smul, subgroupCharacterZeroExt_mul_right] at h1
    exact mul_left_cancel₀ (θ h).ne_zero h1
  have hl2 : ∀ (h : H) w, l (ρ h w) = θ h * l w := by
    intro h w
    have : l ∘ₗ ρ h = (θ h : C) • l := b.ext fun q => by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, hb, tr, smul_eq_mul]
      rw [← Module.End.mul_apply, ← map_mul, hl, hl, subgroupCharacterZeroExt_mul_left]
    exact LinearMap.congr_fun this w
  let F : V →ₗ[C] coindV H.subtype (characterRep θ) :=
    { toFun := fun w => ⟨fun g => l (ρ g w), (mem_ind θ _).2 fun h g => by
        rw [map_mul, Module.End.mul_apply, hl2]⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  let F' : ρ.IntertwiningMap (Ind H θ) := F.intertwiningMap_of_isIntertwiningMap _ _ fun g w => by
    ext x
    rw [ind_apply]
    simp [F]
  have hinj : Function.Injective F' := by
    refine (IsIrreducible.injective_or_eq_zero F').resolve_right fun h => ?_
    have h1 : F' v = 0 := by rw [h]; rfl
    have h2 : l (ρ ((1 : H) : G) v) = 0 := congrFun (congrArg Subtype.val h1) _
    rw [hl, subgroupCharacterZeroExt_coe] at h2
    exact (θ 1).ne_zero h2
  obtain ⟨hf, hle⟩ := ind_dim θ h0
  have := Module.Finite.of_basis b
  have hV : Module.finrank C V = H.index := by
    rw [Module.finrank_eq_card_basis b, Subgroup.index, Nat.card_eq_fintype_card]
  have hge := LinearMap.finrank_le_finrank_of_injective (f := F) hinj
  exact ⟨F'.ofBijective ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := F) (by omega)).1 hinj⟩⟩

end Ind

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open Module

universe u

namespace Dyadic

variable {F Ω W : Type u} [Field F] [Field Ω] [Algebra F Ω] [Group W] {m : ℕ}
  (D : Dyadic F Ω W m)

theorem val_lt (σ : Ω ≃ₐ[F] Ω) {a : Ω} (ha : D.𝒪.valuation a < 1) :
    D.𝒪.valuation (σ a) < 1 := by
  by_contra h
  rcases eq_or_ne a 0 with rfl | h0
  · simp at h
  have h1 : (σ a)⁻¹ ∈ D.𝒪 := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ (not_lt.1 h)
  have h2 := D.stable σ.symm _ h1
  rw [map_inv₀, AlgEquiv.symm_apply_apply, ← ValuationSubring.valuation_le_one_iff, map_inv₀,
    inv_le_one₀ (zero_lt_iff.2 (by simpa using h0))] at h2
  exact absurd ha (not_lt.2 h2)

theorem pm {σ : Ω ≃ₐ[F] Ω} (h : σ ∈ D.K.fixingSubgroup) : σ D.α = D.α ∨ σ D.α = -D.α := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, D.sq, map_add, map_one, map_mul, AlgEquiv.commutes,
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 h _ D.xK]

variable [CharZero F] [IsGalois F Ω]

end Dyadic

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open Representation Module

universe u

variable {C G V : Type u} [Field C] [Group G] [AddCommGroup V] [Module C V]

theorem span_tr {ρ : Representation C G V} (hρ : ρ.IsIrreducible) {v : V} (hv : v ≠ 0)
    (T : Submodule C V) (hT : ∀ g, ρ g v ∈ T) : T = ⊤ := by
  rcases ((irr_iff ρ).1 hρ).2 (Submodule.span C (Set.range fun g => ρ g v)) (fun g w hw => by
    have : (Submodule.span C (Set.range fun g => ρ g v)).map (ρ g) ≤
        Submodule.span C (Set.range fun g => ρ g v) := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨g * x, by simp⟩
    exact this ⟨w, hw, rfl⟩) with h | h
  · have : ρ 1 v ∈ Submodule.span C (Set.range fun g => ρ g v) := Submodule.subset_span ⟨1, rfl⟩
    rw [h] at this
    exact absurd (by simpa using this) hv
  · rw [eq_top_iff, ← h, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact hT x

theorem cliff_line {m : ℕ} {ρ : Representation C G V} (N : Subgroup G) [hN : N.Normal]
    (hm : m.Prime) (hV : finrank C V = m) (hρ : ρ.IsIrreducible) :
    Representation.IsIrreducible (ρ.comp N.subtype) ∨
      ∃ v : V, v ≠ 0 ∧ ∀ a ∈ N, ∃ c : C, ρ a v = c • v := by
  classical
  have : Module.Finite C V := Module.finite_of_finrank_pos (hV ▸ hm.pos)
  obtain ⟨v₀, hv₀⟩ := ((irr_iff ρ).1 hρ).1
  let St : Submodule C V → Prop := fun U => ∀ a ∈ N, ∀ v ∈ U, ρ a v ∈ U
  have hex : ∃ d, ∃ U, St U ∧ U ≠ ⊥ ∧ finrank C U = d :=
    ⟨_, ⊤, fun _ _ _ _ => trivial, (Submodule.ne_bot_iff _).2 ⟨v₀, trivial, hv₀⟩, rfl⟩
  obtain ⟨U, hU, hU0, hd⟩ := Nat.find_spec hex
  have hmin : ∀ U', St U' → U' ≠ ⊥ → finrank C U ≤ finrank C U' := fun U' h1 h2 =>
    hd ▸ Nat.find_min' hex ⟨U', h1, h2, rfl⟩
  have hpos : 0 < finrank C U := by
    rw [Nat.pos_iff_ne_zero]
    exact fun h => hU0 (Submodule.finrank_eq_zero.1 h)
  have hex2 : ∃ k, ∃ T, St T ∧ finrank C U ∣ finrank C T ∧ m - finrank C T = k :=
    ⟨_, ⊥, fun _ _ _ h => by simp_all, by simp, rfl⟩
  obtain ⟨T, hT, hdv, hk⟩ := Nat.find_spec hex2
  have hle : ∀ g, U.map (ρ g) ≤ T := by
    intro g
    by_contra hc
    have hS : St (U.map (ρ g)) := by
      rintro a ha _ ⟨w, hw, rfl⟩
      refine ⟨_, hU _ (hN.conj_mem' _ ha g) _ hw, ?_⟩
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
      congr 2; group
    have hr : finrank C (U.map (ρ g)) = finrank C U :=
      (Submodule.equivMapOfInjective _ ((injective_iff_map_eq_zero _).2 fun x hx => by
        by_contra h; exact app_ne h g hx) U).finrank_eq.symm
    have hbot : T ⊓ U.map (ρ g) = ⊥ := by
      by_contra hb
      have h1 := hmin (T ⊓ U.map (ρ g))
        (fun a ha v hv => Submodule.mem_inf.2 ⟨hT a ha v hv.1, hS a ha v hv.2⟩) hb
      have h2 := Submodule.eq_of_le_of_finrank_le (inf_le_right : T ⊓ U.map (ρ g) ≤ _) (hr ▸ h1)
      exact hc (h2 ▸ inf_le_left)
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq T (U.map (ρ g))
    rw [hbot, finrank_bot, hr, add_zero] at h3
    have h4 := Nat.find_min' hex2 ⟨T ⊔ U.map (ρ g), fun a ha v hv => by
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
      rw [map_add]
      exact Submodule.add_mem_sup (hT a ha x hx) (hS a ha y hy),
      h3 ▸ dvd_add hdv dvd_rfl, rfl⟩
    have h5 := Submodule.finrank_le (T ⊔ U.map (ρ g))
    omega
  obtain ⟨v, hvU, hv⟩ := (Submodule.ne_bot_iff U).1 hU0
  have hTt : T = ⊤ := span_tr hρ hv T fun g => hle g ⟨v, hvU, rfl⟩
  rw [hTt, finrank_top, hV] at hdv
  rcases (Nat.dvd_prime hm).1 hdv with h | h
  · refine Or.inr ⟨v, hv, fun a ha => ?_⟩
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hvU⟩ : U)
      (fun h => hv (congrArg Subtype.val h))).1 h ⟨_, hU a ha v hvU⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  · refine Or.inl ((irr_iff _).2 ⟨⟨v, hv⟩, fun U' hU' => ?_⟩)
    by_cases hb : U' = ⊥
    · exact Or.inl hb
    have := hmin U' (fun a ha => hU' ⟨a, ha⟩) hb
    exact Or.inr (Submodule.eq_top_of_finrank_eq
      (le_antisymm (Submodule.finrank_le _) (by omega)))

theorem cliff_eig {m : ℕ} {ρ : Representation C G V} (N : Subgroup G) [hN : N.Normal]
    (hm : m.Prime) (hV : finrank C V = m) (hρ : ρ.IsIrreducible) {v : V} (hv : v ≠ 0)
    (he : ∀ a ∈ N, ∃ c : C, ρ a v = c • v) :
    (∀ n ∈ N, ∃ c : C, ∀ v, ρ n v = c • v) ∨
      ∃ (H : Subgroup G) (χ : H →* Cˣ), N ≤ H ∧ H.index = m ∧
        (∀ h : H, ρ h v = (χ h : C) • v) ∧ Nonempty (ρ.Equiv (Ind H χ)) := by
  classical
  have : Module.Finite C V := Module.finite_of_finrank_pos (hV ▸ hm.pos)
  choose! ψ he using he
  let H : Subgroup G :=
    { carrier := {w | ∀ a ∈ N, ψ a = ψ (w * a * w⁻¹)}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy a ha => by
        rw [hy a ha, hx _ (hN.conj_mem _ ha y)]; congr 1; group
      inv_mem' := fun {x} hx a ha => by
        rw [hx _ (hN.conj_mem _ ha x⁻¹)]; congr 1; group }
  have hd : ∀ w ∉ H, ∃ a ∈ N, ψ a ≠ ψ (w * a * w⁻¹) := fun w hw => by
    by_contra hc
    push Not at hc
    exact hw hc
  have hNH : N ≤ H := fun n hn a ha => by
    have h1 := he _ (hN.conj_mem _ ha n)
    have h2 : ρ (n * a * n⁻¹) v = ψ a • v := by
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, he _ (N.inv_mem hn),
        map_smul, he _ ha, smul_comm, map_smul, ← he _ (N.inv_mem hn)]
      simp
    exact smul_left_injective C hv (h2.symm.trans h1)
  let W : Submodule C V :=
    { carrier := {w | ∀ a ∈ N, ρ a w = ψ a • w}
      add_mem' := fun hx hy a ha => by rw [map_add, hx a ha, hy a ha, smul_add]
      zero_mem' := by simp
      smul_mem' := fun c x hx a ha => by rw [map_smul, hx a ha, smul_comm] }
  have hW : ∀ h ∈ H, ∀ w ∈ W, ρ h w ∈ W := fun h hh w hw a ha => by
    have := H.inv_mem hh a ha
    rw [inv_inv] at this
    rw [this]
    exact eig_tr hw h ⟨a, ha⟩
  have hfin : Finite (G ⧸ H) := (linearIndependent_translates_of_distinct_characters hv he hd).finite
  have := Fintype.ofFinite (G ⧸ H)
  let F : (G ⧸ H → W) →ₗ[C] V :=
    ∑ q : G ⧸ H, (ρ q.out) ∘ₗ W.subtype ∘ₗ LinearMap.proj q
  have hF : ∀ c, F c = ∑ q : G ⧸ H, ρ q.out (c q) := fun c => by simp [F]
  have hinj : Function.Injective F := (injective_iff_map_eq_zero _).2 fun c hc => by
    ext q
    have := eig_mem (fun a : N => ρ a) (fun (q : G ⧸ H) (a : N) => ψ (q.out⁻¹ * a * q.out))
      (eig_dist hd) ⊥ (by simp) Finset.univ (fun q => ρ q.out (c q))
      (fun q a => eig_tr (c q).2 _ a) (by rw [← hF, hc]; trivial) q (Finset.mem_univ _)
    by_contra h
    exact app_ne h _ this
  have hsurj : LinearMap.range F = ⊤ := span_tr hρ hv _ fun g => by
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    refine ⟨Pi.single (QuotientGroup.mk g) ⟨_, hW _ (H.inv_mem h.2) v he⟩, ?_⟩
    rw [hF, Finset.sum_eq_single (QuotientGroup.mk g) (fun q _ hq => by simp [hq]) (by simp)]
    simp [hh]
  have hdim : H.index * finrank C W = m := by
    have := (LinearEquiv.ofBijective F ⟨hinj, LinearMap.range_eq_top.1 hsurj⟩).finrank_eq
    rw [hV, Module.finrank_pi_fintype] at this
    simpa [Subgroup.index] using this
  rcases (Nat.dvd_prime hm).1 (Dvd.intro _ hdim) with h | h
  · left
    have : W = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h, one_mul] at hdim; omega)
    exact fun n hn => ⟨ψ n, fun w => (show w ∈ W from this ▸ trivial) n hn⟩
  · right
    have h1 : finrank C W = 1 := by
      rw [h] at hdim
      exact (mul_eq_left₀ hm.ne_zero).1 hdim
    have h2 : ∀ h : H, ∃ c : C, ρ h v = c • v := fun h => by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, he⟩ : W)
        (fun h => hv (congrArg Subtype.val h))).1 h1 ⟨_, hW h h.2 v he⟩
      exact ⟨c, (congrArg Subtype.val hc).symm⟩
    choose c hc using h2
    let χ : H →* C :=
      { toFun := c
        map_one' := smul_left_injective C hv (by simp [← hc])
        map_mul' := fun x y => smul_left_injective C hv (by
          simp only [← hc]
          rw [Subgroup.coe_mul, map_mul, Module.End.mul_apply, hc, map_smul, hc, smul_smul,
            mul_comm]) }
    obtain ⟨b, hb⟩ := exists_basis hv he hd (h ▸ hm.ne_zero) (hV.trans h.symm)
    exact ⟨H, χ.toHomUnits, hNH, h, hc, equiv_ind _ hρ hc b hb (h ▸ hm.ne_zero)⟩

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open Representation Module NumberField Topology

universe u

theorem no_cm (F M : Type u) [Field F] [NumberField F] [IsTotallyReal F] [Field M] [Algebra F M]
    [FiniteDimensional F M] (h : Odd (finrank F M)) (M₀ : Subfield M) [CharZero M₀] :
    ¬ IsCMField M₀ := by
  classical
  intro hc
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hφ := IsTotallyReal.complexEmbedding_isReal φ
  let _ : Algebra F ℂ := φ.toAlgebra
  let cj : ℂ →ₐ[F] ℂ :=
    { starRingEnd ℂ with commutes' := fun x => congr($(ComplexEmbedding.isReal_iff.1 hφ) x) }
  have hinv : Function.Involutive (fun f : M →ₐ[F] ℂ => cj.comp f) := fun f => by
    ext x; simp [cj]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨f, hf⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1)
    (σ := hinv.toPerm) (by
      rw [AlgHom.card]
      exact fun h2 => (Nat.not_even_iff_odd.2 h) (even_iff_two_dvd.2 h2))
    (by ext g x; simp [sq, cj])
  have := hc.to_isTotallyComplex
  refine IsTotallyComplex.complexEmbedding_not_isReal ((f : M →+* ℂ).comp M₀.subtype) ?_
  rw [ComplexEmbedding.isReal_iff]
  ext x
  exact congr($hf x)

end LiftingRingComputation
end
