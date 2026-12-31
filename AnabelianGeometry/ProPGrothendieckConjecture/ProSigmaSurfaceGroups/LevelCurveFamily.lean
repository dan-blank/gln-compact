import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateTheorems

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q]

omit [TopologicalSpace Q] in
theorem exists_surjective_restrict_mulAut {V : Subgroup Q} (κ : MulAut Q) (h : ∀ d, κ d ∈ V ↔ d ∈ V) :
    ∃ κV : V →* V, Function.Surjective κV ∧ ∀ v, (κV v : Q) = κ v :=
  ⟨((κ : Q →* Q).comp V.subtype).codRestrict V fun w => (h _).2 w.2,
    fun v => ⟨⟨κ.symm v, (h _).1 (by simp)⟩, Subtype.ext (κ.apply_symm_apply v)⟩, fun _ => rfl⟩

theorem fam_fix {T : BranchedGaloisCover k Q} {V : Subgroup Q} {N : Subgroup V} {σ τ κ B} (h : T.LiesOverWithActionFixing σ τ κ B) {κV : V →* V}
    (hs : Function.Surjective κV) (hκ : ∀ v, (κV v : Q) = κ v) (hk : ∀ v, κV v ∈ N ↔ v ∈ N) (y : T.KK) :
    (∀ v ∈ N, T.af v (τ y) = τ y) ↔ ∀ v ∈ N, T.af v y = y := by
  refine ⟨fun H v hv => τ.injective ?_, fun H v hv => ?_⟩
  · rw [h.2.1, ← hκ]; exact H _ ((hk v).2 hv)
  · obtain ⟨v, rfl⟩ := hs v
    rw [hκ, ← h.2.1, H v ((hk v).1 hv)]

theorem exists_lift_restrict_of_range_stable {D : Type} [Group D] [TopologicalSpace D] {T : BranchedGaloisCover k Q} {V : Subgroup Q} {r : V →* D} (hr : Function.Surjective r)
    {U : BranchedGaloisCover k D} {J : U.KK →ₐ[k] T.KK} (hJ : ∀ v z, J (U.af (r v) z) = T.af v (J z)) {σ τ κ B} (h : T.LiesOverWithActionFixing σ τ κ B) {κV : V →* V}
    (hκ : ∀ v, (κV v : Q) = κ v) {μ : MulAut D} (hμ : ∀ v, μ (r v) = r (κV v))
    (hτ : ∀ y, τ y ∈ Set.range J ↔ y ∈ Set.range J) (B1 : Finset U.KK) (hB : ∀ z ∈ B1, J z ∈ B) :
    ∃ ψ, U.LiesOverWithActionFixing σ ψ μ B1 ∧ ∀ z, J (ψ z) = τ (J z) := by
  obtain ⟨ψ, hψ⟩ := exists_ringAut_restrict_of_mem_range_iff (J : U.KK →+* T.KK) τ hτ
  replace hψ : ∀ z, J (ψ z) = τ (J z) := hψ
  have ij : Function.Injective J := (J : U.KK →+* T.KK).injective
  refine ⟨ψ, ⟨fun c => ij ?_, fun d z => ij ?_, fun z hz => ij ?_⟩, hψ⟩
  · rw [hψ, J.commutes, J.commutes, h.1]
  · obtain ⟨v, rfl⟩ := hr d
    rw [hψ, hμ, hJ, hJ, h.2.1, hκ, hψ]
  · rw [hψ, h.2.2 _ (hB z hz)]

theorem fam_pin {T : BranchedGaloisCover k Q} {V : Subgroup Q} {B0 : Finset T.KK} (h0 : ∀ d, d ∈ V ↔ ∀ z ∈ B0, T.af d z = z)
    {σ τ κ B} (h : T.LiesOverWithActionFixing σ τ κ B) (hB : B0 ⊆ B) (d : Q) : κ d ∈ V ↔ d ∈ V := by
  rw [h0, h0]
  refine forall₂_congr fun z hz => ?_
  have e := h.2.2 z (hB hz)
  conv_lhs => rw [← e, ← h.2.1]
  exact τ.injective.eq_iff

variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

variable (p) in
structure FullTowerOfLevel (T : BranchedGaloisCover k Q) (V : Subgroup Q) (n : ℕ) where
  F : Type
  [i1 : Group F]
  [i2 : TopologicalSpace F]
  [i3 : IsTopologicalGroup F]
  [i4 : CompactSpace F]
  [i5 : T2Space F]
  [i6 : TotallyDisconnectedSpace F]
  q : V →* F
  up : ProfiniteSurfaceGroupLocal.Up p V q
  α : Fin n → (⊤ : Subgroup F)
  β : Fin n → (⊤ : Subgroup F)
  sg : IsOddProPSurfaceGroup p α β
  S : BranchedGaloisCover k F
  fu : S.IsFreeOnPlacesWithGenus n
  j : S.KK →ₐ[k] T.KK
  hj : ∀ v z, j (S.af (q v) z) = T.af v (j z)
  st : ∀ σ τ κ B, T.LiesOverWithActionFixing σ τ κ B → (∀ d, κ d ∈ V ↔ d ∈ V) → ∀ y, τ y ∈ Set.range j ↔ y ∈ Set.range j
attribute [instance] FullTowerOfLevel.i1 FullTowerOfLevel.i2 FullTowerOfLevel.i3 FullTowerOfLevel.i4 FullTowerOfLevel.i5 FullTowerOfLevel.i6

end ProPGrothendieck.ProSigmaSurfaceGroups
