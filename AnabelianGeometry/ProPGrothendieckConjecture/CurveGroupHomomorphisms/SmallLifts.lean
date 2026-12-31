import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.TowerMapDescent
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.SmallAutomorphisms

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)

theorem exists_openSubgroup_fixing_finset₂ {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E] (S : Finset E) :
    ∃ U : OpenSubgroup (E ≃ₐ[F] E), ∀ s ∈ U, ∀ x ∈ S, s x = x := by
  have : FiniteDimensional F (adjoin F (S : Set E)) :=
    finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact ⟨⟨_, (adjoin F (S : Set E)).fixingSubgroup_isOpen⟩, fun s hs x hx =>
    (mem_fixingSubgroup_iff _ _).1 hs x (subset_adjoin _ _ hx)⟩

section
variable {K Ω Q : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {L : IntermediateField K Ω} [Group Q]
  [TopologicalSpace Q] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] {C : Set (ValuationSubring L)}
  {T : BranchedGaloisCover (algebraicClosure K Ω) Q} {e : T.KK →ₐ[algebraicClosure K Ω] Ω} {P : (Ω ≃ₐ[L] Ω) → MulAut Q → Prop}

omit [CharZero K] [IsAlgClosed Ω] in
theorem small_lift_of_small_galois_element (hc : Cv L C) (hb : ∀ s : Ω ≃ₐ[L] Ω, ∃ σ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ (∀ z, e (τ z) = s (e z)) ∧ P s κ)
    (B : Finset T.KK) : ∃ U : OpenSubgroup (Ω ≃ₐ[L] Ω), ∀ s ∈ U, ∃ σ τ κ, T.LiesOverWithActionFixing σ τ κ B ∧
      (∀ x : algebraicClosure K Ω, s (x : Ω) = (σ x : Ω)) ∧ P s κ := by
  classical
  have := hc.2.2.2.1
  obtain ⟨U, hU⟩ := exists_openSubgroup_fixing_finset₂ (F := L) (B.image e)
  refine ⟨U, fun s hs => ?_⟩
  obtain ⟨σ, τ, κ, ho, h1, h2⟩ := hb s
  refine ⟨σ, τ, κ, ⟨ho.1, ho.2.1, fun z hz => e.toRingHom.injective ?_⟩, fun x => ?_, h2⟩
  · exact (h1 z).trans (hU s hs _ (Finset.mem_image_of_mem _ hz))
  · have := h1 (algebraMap _ _ x)
    rw [ho.1, e.commutes, e.commutes] at this
    exact this.symm

theorem smallLift_key (hl : RestrictionToConstantsOpenSurjective) (hc : Cv L C) (hb : ∀ s : Ω ≃ₐ[L] Ω, ∃ σ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ (∀ z, e (τ z) = s (e z)) ∧ P s κ)
    (U0 : OpenSubgroup (Ω ≃ₐ[L] Ω)) (B : Finset T.KK) : ∃ c : Finset (algebraicClosure K Ω),
    ∀ σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω, (∀ x ∈ c, σ x = x) → ∃ s ∈ U0,
      (∀ x : algebraicClosure K Ω, s (x : Ω) = (σ x : Ω)) ∧ ∃ τ κ, T.LiesOverWithActionFixing σ τ κ B ∧ P s κ := by
  obtain ⟨U, hU⟩ := small_lift_of_small_galois_element hc hb B
  obtain ⟨c, h⟩ := (hl K Ω L C hc).2.2.2.2 (U0 ⊓ U)
  refine ⟨c, fun σ hσ => ?_⟩
  obtain ⟨s, hs, h1⟩ := h σ hσ
  rw [OpenSubgroup.mem_inf] at hs
  obtain ⟨σ', τ, κ, ho, h2, h3⟩ := hU s hs.2
  obtain rfl : σ' = σ := funext fun x => Subtype.ext ((h2 x).symm.trans (h1 x))
  exact ⟨s, hs.1, h1, τ, κ, ho, h3⟩

theorem tower_stable_of_cyclotomicCharacter_relation (p : ℕ) [Fact p.Prime] (hl : RestrictionToConstantsOpenSurjective) (hc : Cv L C)
    (hb : ∀ s : Ω ≃ₐ[L] Ω, ∃ σ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ (∀ z, e (τ z) = s (e z)) ∧ P s κ)
    (U0 : OpenSubgroup (Ω ≃ₐ[L] Ω)) {R : ℤ_[p]ˣ → MulAut Q → Prop}
    (hR : ∀ s ∈ U0, ∀ κ, P s κ → R (cyclotomicCharacter Ω p s.toRingEquiv) κ) : T.SmallAutomorphismsLiftToTowers p T K R := by
  classical
  intro B B'
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨c, h⟩ := smallLift_key hl hc hb U0 (B ∪ B')
  refine ⟨c, fun σ hσ => ?_⟩
  obtain ⟨s, hs, h0, τ, κ, ⟨h1, h2, h4⟩, h5⟩ := h σ hσ
  refine ⟨τ, τ, κ, ⟨h1, h2, fun z hz => h4 z (Finset.mem_union_left _ hz)⟩,
    ⟨h1, h2, fun z hz => h4 z (Finset.mem_union_right _ hz)⟩, ?_⟩
  rw [← CurvesBelowTowersStatements.chi_eq p (algebraMap (algebraicClosure K Ω) Ω) σ.toRingEquiv s.toRingEquiv fun x => (h0 x).symm]
  exact hR s hs κ h5
end

end ProPGrothendieck
