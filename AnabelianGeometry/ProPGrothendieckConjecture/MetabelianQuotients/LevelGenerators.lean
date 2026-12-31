import AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith)

theorem exists_finset_determining_map_up_to_subgroup {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (T : BranchedGaloisCover k Q) (V : Subgroup Q) (hV : IsOpen (V : Set Q)) :
    ∃ B : Finset T.KK, (∀ z ∈ B, ∀ d ∈ V, T.af d z = z) ∧
      (∀ (Ω : Type) [Field Ω] (f f' : T.KK →+* Ω), (∀ c, f (algebraMap k _ c) = f' (algebraMap k _ c)) → (∀ z ∈ B, f z = f' z) →
        ∀ z, (∀ d ∈ V, T.af d z = z) → f z = f' z) ∧
      ∀ (σ : k → k) (τ τ' : RingAut T.KK), Function.Surjective σ → (∀ c, τ (algebraMap k _ c) = algebraMap k _ (σ c)) →
        (∀ c, τ' (algebraMap k _ c) = algebraMap k _ (σ c)) → (∀ z ∈ B, τ z = z) → (∀ z ∈ B, τ' z = z) →
        ∃ d ∈ V, ∀ z, τ' z = T.af d (τ z) := by
  obtain ⟨hm, hG, -, -⟩ := ga_holds₂ k Q T
  obtain ⟨⟨n, _, _, _, -⟩, -, hg⟩ := hG V hV
  have h1 : Algebra.EssFiniteType k (RatFunc k) :=
    IntermediateField.fg_top_iff.1 ⟨{RatFunc.X}, by rw [Finset.coe_singleton]; exact RatFunc.adjoin_X⟩
  obtain ⟨B, hB⟩ := IntermediateField.essFiniteType_iff.1
    (Algebra.EssFiniteType.comp k (RatFunc k) (fx k T.af V))
  have e : ∀ (Ω : Type) [Field Ω] (f f' : T.KK →+* Ω), (∀ c, f (algebraMap k _ c) = f' (algebraMap k _ c)) →
      (∀ z ∈ B, f z = f' z) → ∀ z, (∀ d ∈ V, T.af d z = z) → f z = f' z := by
    intro Ω _ f f' h h' z hz
    rw [← hm, ← hB] at hz
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => exact h' x hx
    | algebraMap x => exact h x
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  refine ⟨B, fun z hz => (hm V z).1 (hB ▸ IntermediateField.subset_adjoin _ _ hz), e, fun σ τ τ' hs h h' hb hb' => ?_⟩
  obtain ⟨d, hd, hu⟩ := hg (τ.symm.trans τ') fun z hz =>
    e _ (τ.symm.trans τ' : T.KK ≃+* T.KK) (RingHom.id _) (fun c => by
      obtain ⟨c, rfl⟩ := hs c
      show τ' (τ.symm _) = _
      rw [← h, τ.symm_apply_apply, h', h]; rfl) (fun z hz => by
      show τ' (τ.symm z) = z
      conv_lhs => rw [← hb z hz, τ.symm_apply_apply, hb' z hz]) z ((hm _ _).1 hz)
  refine ⟨d, hd, fun z => ?_⟩
  rw [← hu]
  show _ = τ' (τ.symm (τ z))
  rw [τ.symm_apply_apply]

end ProPGrothendieck.MetabelianQuotients
