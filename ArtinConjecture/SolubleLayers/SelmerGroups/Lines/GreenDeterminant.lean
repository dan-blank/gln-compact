import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GreenMatrix
import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GreenSkewSymmetry
import ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.Main

namespace ArtinSoluble.MatRep.Lined
open Matrix Lines Charts Module

variable {p : ℕ} [Fact p.Prime] {A A' R R' ι ι' ν : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [CommRing A'] [IsLocalRing A'] [IsNoetherianRing A']
  [IsAdicComplete (IsLocalRing.maximalIdeal A') A'] [CommRing R] [CommRing R'] [Algebra A R]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ν] [DecidableEq ν]
  {E : ImagQuad p} {K : LimitField p} {ρ : MatRep K.toSubgroup ν R} {S Z : Set (Place p)} {Q : ι → Marked p}
  {ℓ : ι → ν → R} {e : ι → ν → R}

theorem selmerDetGenerator_tate (h : ρ.Lined A E S Z Q ℓ) : (ρ.tate A).selmerDetGenerator A S (S \ Z) = ρ.selmerDetGenerator A S Z := by
  have : CA.IsCNL A := {}
  rw [selmerDetGenerator, selmerDetGenerator, Selmer.selIdeal_tate h.odd h.bal h.rep]

theorem green_dagger {ρ' : MatRep K.toSubgroup ν R} {ℓ' : ι → ν → R} (h : ρ.Lined A E S Z Q ℓ) (h' : ρ'.Lined A E S Z Q ℓ')
    (hΞ : IsUnit (ρ.selmerDetGenerator A S Z)) (hΞ' : IsUnit (ρ'.selmerDetGenerator A S Z)) (he : ρ'.IsDualLines A Q ℓ' e) {c : 𝔾 p}
    {B : Matrix ν ν R} {σ : ι → ι} (conj_mem : ∀ x ∈ K.toSubgroup, c * x * c⁻¹ ∈ K.toSubgroup)
    (level : ∀ w, c • w ∈ S → w ∈ S) (equiv : ∀ x y : K.toSubgroup, c * x * c⁻¹ = y → B * ρ y = ρ'.tate A x * B)
    (invol : Function.Involutive σ)
    (line : ∀ i, ∃ g : K.toSubgroup, (↑g * c) • Q i = ⟨(Q (σ i)).w, (Q (σ i)).τ⁻¹, (Q (σ i)).φ⟩ ∧ e i ᵥ* B = ℓ (σ i) ᵥ* ρ g)
    (hZ : ∀ w ∈ S \ Z, c • w ∈ Z) (z w : ι) : ρ.green A S Z Q ℓ (σ w) (σ z) = -ρ'.green A S Z Q ℓ' z w := by
  have := h'.reciprocity he (by simp) ((h'.lineSpace_eq_green hΞ').ge (frame_mulVec_mem _ _ (Pi.single w 1)))
    (h.transport_mem_of conj_mem level equiv invol line hZ
      ((h.lineSpace_eq_green hΞ).ge (frame_mulVec_mem _ _ (Pi.single (σ z) 1))))
  simpa [Finset.sum_add_distrib, Matrix.one_apply, invol.injective.eq_iff, eq_neg_iff_add_eq_zero] using this

theorem mem_cocycles_of_s (h : ρ.Lined A E S Z Q ℓ) {k : K.toSubgroup → ν → R} (hk : k ∈ ρ.cocycles A (S ∪ primes K Q))
    (h0 : ∀ i, sf K Q ℓ k (.inl i) = 0) : k ∈ ρ.cocycles A S := by
  refine lower hk (fun g hg x => by simp [h.rep.unr g hg]) fun w hw hS => ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hw.resolve_left hS)
  refine ⟨_, h.new.deep i, h.new.not_mem i, hi, (h.line i).isBlock.ker_inj _ (h0 i) ?_⟩
  simpa [h.τ_eq, sub_eq_zero] using (Lines.rel hk (h.new.deep i)).symm

variable {κ : Type} [Field κ] [Algebra A κ] {ρ : MatRep K.toSubgroup ν κ} {ℓ : ι → ν → κ} {Z' : Set (Place p)}

theorem finrank_H1 (h : ρ.Lined A E S Z Q ℓ) (hΞ : ρ.selmerDetGenerator A S Z ≠ 0) (hr : ∀ v ∈ Z, localInv ρ.lin v = ⊥)
    (hr' : ∀ v ∈ S, localInv (ρ.tate A).lin v = ⊥) :
    finrank κ (ρ.SelmerClasses A S ∅) = K.toSubgroup.relIndex E.E * Fintype.card ν := by
  have : CA.IsCNL A := {}
  obtain ⟨n, v, hv⟩ := h.bal.level.exists_reps
  obtain ⟨z, hz⟩ := h.nonempty
  have k := Selmer.finrank_Sel (Z := ∅) h.odd (E.complex.mono h.bal.le) h.bal.level (fun _ _ _ a => a) (Set.empty_subset _) h.rep
    (v := Empty.elim) ⟨nofun, nofun, nofun⟩ (v' := v) (by simpa using hv)
  have a := (Selmer.selDet_ne_zero_iff h.odd (Selmer.balanced_compl h.bal) (h.rep.tate h.bal.level.pPlaces_subset)
    fun v a => hr' v a.1).1 (h.selmerDetGenerator_tate ▸ hΞ)
  rw [show (ρ.tate A).SelmerClasses A S (S \ ∅) = ⊥ from eq_bot_mono
      (Submodule.map_mono (inf_le_inf_left (a := trivialOn (ρ.tate A).lin (S \ Z)) _ fun _ b v c => b v ⟨c.1, id⟩)) a,
    show ρ.lin.invariants = ⊥ from bot_unique fun _ a => (hr z hz).le fun g _ => a g,
    show (ρ.tate A).lin.invariants = ⊥ from bot_unique fun _ a => (hr' z (h.bal.upper hz).1).le fun g _ => a g,
    Finset.sum_eq_zero (ι := Fin n) fun i _ => by rw [hr' _ (hv.mem i), finrank_bot],
    ← Subgroup.relIndex_mul_index (K := E.E.toSubgroup) h.bal.le, E.index_eq] at k
  simpa using k

theorem rank_le (h : ρ.Lined A E S Z Q ℓ) (hb : IsBalanced E.star K S Z') (hΞ : ρ.selmerDetGenerator A S Z ≠ 0)
    (hΞ' : ρ.selmerDetGenerator A S Z' ≠ 0) (hr : ∀ v ∈ Z, localInv ρ.lin v = ⊥) (hr' : ∀ v ∈ S, localInv (ρ.tate A).lin v = ⊥) :
    (ρ.green A S Z Q ℓ - ρ.green A S Z' Q ℓ).rank ≤ K.toSubgroup.relIndex E.E * Fintype.card ν := by
  have h' : ρ.Lined A E.star S Z' Q ℓ := { h with bal := hb }
  obtain ⟨_, _, _, _, _, P, -⟩ := h.rep.exists_presents_Z1 (E.complex.mono h.bal.le) h.bal.level
  have : Module.Finite κ (ρ.cocycles A S) := .equiv (P.equiv κ)
  have : Module.Finite κ (ρ.SelmerClasses A S ∅) := Module.Finite.map _ _
  rw [← h.finrank_H1 hΞ hr hr']
  refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le (LinearMap.funLeft κ κ Sum.inr ∘ₗ
    (LinearMap.range (cobd ρ.lin)).liftQ (sf K Q ℓ) fun _ ⟨v, e⟩ => e ▸ h.sf_coboundary_eq_zero v) _)
  rintro _ ⟨x, rfl⟩
  obtain ⟨k, hk, e⟩ := (h.lineSpace_eq_green hΞ.isUnit).ge (frame_mulVec_mem _ _ x)
  obtain ⟨k', hk', e'⟩ := (h'.lineSpace_eq_green hΞ'.isUnit).ge (frame_mulVec_mem _ _ x)
  refine ⟨_, ⟨k - k', ⟨h.mem_cocycles_of_s (sub_mem hk.1 hk'.1) fun i => ?_, nofun⟩, rfl⟩, funext fun i => ?_⟩
  · rw [map_sub, e, e']; simp [mulVec]
  · change sf K Q ℓ (k - k') (.inr i) = _
    rw [map_sub, e, e', mulVecLin_apply, sub_mulVec]; simp [mulVec]

theorem rank_eq (h : ρ.Lined A E S Z Q ℓ) (hb : IsBalanced E.star K S Z') (hΞ : ρ.selmerDetGenerator A S Z ≠ 0)
    (hΞ' : ρ.selmerDetGenerator A S Z' ≠ 0) (hk : ρ.IsBundlePoint A S Q ℓ) :
    (ρ.green A S Z Q ℓ - ρ.green A S Z' Q ℓ).rank = K.toSubgroup.relIndex E.E * Fintype.card ν := by
  refine (h.rank_le hb hΞ hΞ' (fun v a => hk.reg v (h.bal.upper a).1) hk.reg_tate).antisymm ?_
  have h' : ρ.Lined A E.star S Z' Q ℓ := { h with bal := hb }
  obtain ⟨m, Y, hm, ⟨D, hD⟩, e, -⟩ := h.bundle_Y (k := κ) h.odd hk
  rw [← h.bundle_sup (k := κ) h.odd hk hb, h.lineSpace_eq_green hΞ.isUnit, h'.lineSpace_eq_green hΞ'.isUnit] at e
  generalize ρ.green A S Z Q ℓ = G, ρ.green A S Z' Q ℓ = G' at *
  have h1 : m ≤ Y.rank := by simpa [hD] using rank_mul_le_right D Y
  have le : colSpan Y ≤ colSpan (frame ∅ G') ⊔ colSpan (fromRows (0 : Matrix ι ι κ) (1 : Matrix ι ι κ) * (G - G')) := by
    rw [← e, ← colSpan_frame, ← colSpan_frame]
    refine sup_le ?_ le_sup_left
    rintro _ ⟨x, rfl⟩
    refine Submodule.mem_sup.2 ⟨_, ⟨x, rfl⟩, _, ⟨x, rfl⟩, ?_⟩
    simp only [mulVecLin_apply, ← add_mulVec]
    congr 1; ext (i | i) j <;> simp
  have h2 := h1.trans ((Submodule.finrank_mono le).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (add_le_add (frame ∅ G').rank_le_card_width (rank_mul_le_right _ (G - G')))))
  omega

end ArtinSoluble.MatRep.Lined
