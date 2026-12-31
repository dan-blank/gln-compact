import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.MaximalProPQuotient
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison

noncomputable section
namespace ProPGrothendieck.IR.SingleIrreducibleLayer
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurveSurfaceGroup IntermediateField Cardinal
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap)
theorem unramified_quotients_determined_by_generators (k M Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M] [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] (S : Finset (Place k M)) (hk : #k ≤ 𝔠) :
    ∃ (α β : Fin (FunctionFieldAdelesRiemannRoch.gen k M) → Ω ≃ₐ[M] Ω) (x : Fin S.card → Ω ≃ₐ[M] Ω), ∀ (P : Type) [Group P] [Finite P] (t t' : (Ω ≃ₐ[M] Ω) →* P),
      IsLocallyConstant t → IsLocallyConstant t' → (∀ V O δ, V ∉ S → Ine V O δ → t δ = 1) → (∀ V O δ, V ∉ S → Ine V O δ → t' δ = 1) →
      CuspedSurfaceGroupWeights.rel (t ∘ α) (t ∘ β) (t ∘ x) = 1 ∧ (t' ∘ α = t ∘ α → t' ∘ β = t ∘ β → t' ∘ x = t ∘ x → t' = t) := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have : Algebra.IsAlgebraic M Ω := IsAlgClosure.isAlgebraic
  let e := IsAlgClosure.equiv M (AlgebraicClosure M) Ω
  obtain ⟨E, _, _, _, _, _, _, ρ, hc, hs, hr⟩ := CurveFundamentalGroupGenerators.fundamentalGroupExists_holds k M (AlgebraicClosure M) S
  obtain ⟨α, β, x, -, hE, -⟩ := CurveGroupType.curveGroup_typeTheorem_holds k M E S.card (fun c => (S.equivFin.symm c : Place k M)) S ρ hk
    ⟨Subtype.val_injective.comp S.equivFin.symm.injective, fun V =>
      ⟨fun hV => ⟨S.equivFin ⟨V, hV⟩, by simp⟩, fun ⟨c, hc⟩ => hc ▸ (S.equivFin.symm c).2⟩⟩ ⟨hc, hs, hr⟩
  choose σ hσ using hs
  refine ⟨fun i => e.autCongr (σ (α i)), fun i => e.autCongr (σ (β i)), fun i => e.autCongr (σ (x i)), fun P _ _ => ?_⟩
  let : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  have key : ∀ t : (Ω ≃ₐ[M] Ω) →* P, IsLocallyConstant t → (∀ V O δ, V ∉ S → Ine V O δ → t δ = 1) →
      ∃ s : E →* P, IsLocallyConstant s ∧ (∀ γ, s (ρ γ) = t (e.autCongr γ)) ∧ ∀ y, s y = t (e.autCongr (σ y)) := fun t a b => by
    have hl : IsLocallyConstant (t.comp e.autCongr.toMonoidHom) := a.comp_continuous (continuous_autCongr₂ e)
    obtain ⟨s, c, d⟩ := as_lift ρ (t.comp e.autCongr.toMonoidHom) hc (fun y => ⟨_, hσ y⟩) hl.continuous fun γ h =>
      (hr γ).1 h (t.comp e.autCongr.toMonoidHom).ker inferInstance (hl.isOpen_fiber 1) fun V O δ hV hδ => b V _ _ hV (ine_autCongr e hδ)
    exact ⟨s, (IsLocallyConstant.iff_continuous _).2 c, d, fun y => (congrArg s (hσ y).symm).trans (d _)⟩
  intro t t' a a' b b'
  obtain ⟨s, c, d, f⟩ := key t a b
  obtain ⟨s', c', d', f'⟩ := key t' a' b'
  have r : CuspedSurfaceGroupWeights.rel (fun i => s (α i)) (fun i => s (β i)) (fun i => s (x i)) = 1 := by rw [← as_rel_map, hE.1, map_one]
  refine ⟨by simp only [f] at r; exact r, fun h1 h2 h3 => MonoidHom.ext fun γ => ?_⟩
  obtain ⟨γ, rfl⟩ := e.autCongr.surjective γ
  rw [← d, ← d', (hE.2 P _ _ _ r).unique ⟨c', fun i => by rw [f, f']; exact congrFun h1 i, fun i => by rw [f, f']; exact congrFun h2 i,
    fun i => by rw [f, f']; exact congrFun h3 i⟩ ⟨c, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩]
theorem Pl_Ie_residue_of_Ine {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (x : Ω) (hx : Algebra.IsAlgebraic k⟮x⟯ Ω) {M : IntermediateField k Ω}
    {V : Place k M} {O : ValuationSubring Ω} {δ : Ω ≃ₐ[M] Ω} (h : Ine V O δ) :
    IsPlaceTrivialOnConstants k O ∧ IsInertiaMap O δ ∧ (∀ z : M, z ∈ V.1 → z.1 ∈ O) ∧ ∀ z ∈ O, ∃ c : k, O.valuation (z - algebraMap k Ω c) < 1 := by
  have a : ∀ z : M, z ∈ V.1 → z.1 ∈ O := fun z m => h.1.ge m
  have b : ∀ c, algebraMap k Ω c ∈ O := fun c => a _ (V.2.1 c)
  have c : O ≠ ⊤ := fun e => V.2.2 (by rw [← h.1, e]; rfl)
  have d := rational_residue_of_isAlgebraic k Ω x hx ⟨O, b, c⟩
  refine ⟨⟨c, fun z o => ?_⟩, (mem_iff_map_mem_iff_valuation_sub_lt_one O δ.toRingEquiv (fun c => δ.commutes (algebraMap k M c)) d).1 h.2, a, d⟩
  obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one k z (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible o.isIntegral))
  exact e ▸ b c
end ProPGrothendieck.IR.SingleIrreducibleLayer
