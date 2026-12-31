import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.IR (ContinuousTwistedCocycles HomologyTrivialStabilizer₂ ActsIrreduciblyOnLayer DetectsOrderPTranslations cs)

theorem e1_mono {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G G' : Set (Q → Q)} (s : G ⊆ G') {O : Subgroup Q} (o : ActsIrreduciblyOnLayer p G O ∧ DetectsOrderPTranslations p G O) : ActsIrreduciblyOnLayer p G' O ∧ DetectsOrderPTranslations p G' O := by
  have t : HomologyTrivialStabilizer₂ p G O ⊆ HomologyTrivialStabilizer₂ p G' O := fun k ⟨⟨c, a, b⟩, d⟩ => ⟨⟨c, s a, b⟩, d⟩
  obtain ⟨⟨ψ, a, b, c⟩, d⟩ := o
  refine ⟨⟨ψ, a, b, fun W x y z => c W x y fun k o => z k (t o)⟩, fun ζ x y z => ?_⟩
  obtain ⟨ψ, N, A, B, a, b, c, e, f⟩ := d ζ x y z
  exact ⟨ψ, N, A, B, a, b, c, fun k o => t (e k o), f⟩

theorem e1_ker {A Q R : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [Monoid R]
    {ρ : A →* MulAut Q} (c : Continuous fun z : A × Q => ρ z.1 z.2) (O : OpenSubgroup Q) {ψ : O.toSubgroup →* R} (o : IsOpen (ψ.ker : Set O.toSubgroup)) :
    ∀ᶠ a in 𝓝 1, ∀ y z : O.toSubgroup, z = ρ a y → ψ z = 1 → ψ y = 1 := by
  let V := ψ.ker.map O.toSubgroup.subtype
  have v : IsOpen (V : Set Q) := O.isOpen.isOpenMap_subtype_val _ o
  have : ∀ᶠ a in 𝓝 (1 : A), ∀ z ∈ (V : Set Q), ρ a⁻¹ z ∈ V := (V.isClosed_of_isOpen v).isCompact.eventually_forall_of_forall_eventually fun z hz =>
    (v.preimage (c.comp (continuous_inv.prodMap continuous_id))).mem_nhds (by simpa using hz)
  refine this.mono fun a h y z e k => ?_
  obtain ⟨w, x, f⟩ := h z ⟨z, k, rfl⟩
  rwa [show y = w from Subtype.ext (by rw [e] at f; simpa using f.symm)]

end ProPGrothendieck.CurveTowers
