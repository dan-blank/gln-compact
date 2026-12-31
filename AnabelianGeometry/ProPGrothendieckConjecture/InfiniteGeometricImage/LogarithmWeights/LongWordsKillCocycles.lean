import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.ExtensionByZero
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.GroupSpan
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.SO.P
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions PowerSeries ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Module
open scoped MvPowerSeries.WithPiTopology Classical
theorem foldr_sub_eq_zero_of_unipotent {C Γ : Type} [Field C] [IsAlgClosed C] [CharZero C] [Group Γ] (l : List Γ) : ∀ (V : Type) [AddCommGroup V] [Module C V] [FiniteDimensional C V] (ρ : Γ →* End C V), (∀ k, IsNilpotent (ρ k - 1)) → finrank C V ≤ l.length →
    ∀ v, l.foldr (fun k b => ρ k b - b) v = 0 := by
  induction l with
  | nil => exact fun V _ _ _ _ _ h v => finrank_zero_iff_forall_zero.1 (Nat.le_zero.1 h) v
  | cons k l I =>
    intro V _ _ _ ρ n h v
    cases subsingleton_or_nontrivial V
    · exact Subsingleton.elim ..
    obtain ⟨x, x0, f⟩ := exists_fixed_vector_of_unipotent₂ n
    obtain ⟨τ, t⟩ := exists_monoidHom_pair_mem (ρ := ρ) (eq_zero_of_zero_pair_mem_intertwined_mkQ (C ∙ x)) fun k => exists_mem_intertwinedPairsOutOf_mkQ fun v m => by obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 m; rwa [map_smul, f]
    have := I _ τ (fun k => isNilpotent_sub_one_of_pair_mem (eq_zero_of_zero_pair_mem_intertwined_mkQ _) t (n k)) (by have := (C ∙ x).finrank_quotient_add_finrank; rw [finrank_span_singleton x0] at this; simp at h; omega) ((C ∙ x).mkQ v)
    rw [List.foldr_hom (C ∙ x).mkQ (g₁ := fun k b => ρ k b - b) fun k b => by rw [map_sub]; congr 1; first | exact t k b | exact (t k b).symm] at this
    obtain ⟨a, e⟩ := Submodule.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 this)
    rw [List.foldr_cons, ← e, map_smul, f, sub_self]
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {U : Subgroup Q} {h : ℕ} {z : Fin h ⊕ Fin h → U} {χ : U →* SurfacePowerSeriesRing p h}
  (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter z χ) {G K : Subgroup (MulAut Q)}
include hQ u
include p2
end ProPGrothendieck.SO.P
