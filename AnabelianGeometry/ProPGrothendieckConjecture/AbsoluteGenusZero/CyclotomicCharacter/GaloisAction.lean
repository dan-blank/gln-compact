import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Basic
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Determinant

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]
theorem ev_and {P Q : Au p → Prop} (a : HoldsOnOpenSubgroup₂ P) (b : HoldsOnOpenSubgroup₂ Q) : HoldsOnOpenSubgroup₂ fun σ => P σ ∧ Q σ := by
  obtain ⟨k, a⟩ := a
  obtain ⟨k', b⟩ := b
  obtain ⟨l, -, h⟩ := exists_common_extension_field k ![k, k']
  exact ⟨l, fun σ g => ⟨a σ (gk_of_field_le (h 0) g), b σ (gk_of_field_le (h 1) g)⟩⟩
theorem ev_all {I : Type} {P : I → Au p → Prop} (s : Finset I) (a : ∀ i, HoldsOnOpenSubgroup₂ (P i)) : HoldsOnOpenSubgroup₂ fun σ => ∀ i ∈ s, P i σ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨⊥, inferInstance⟩, fun _ _ _ n => by simp at n⟩
  | insert i s _ h => exact (ev_and (a i) h).imp fun _ o σ g => (Finset.forall_mem_insert _ _ _).2 (o σ g)
theorem galoisAction_mono_of_isCurveGroupOver {κ L : Type} [Field κ] [Field L] [Algebra (Qb p) L] {b : ConstantFieldWithResidueMap p (Qb p) κ} {k k' : FinitePadicSubfield p} {τ : Au p → ConstantPreservingAut₃ (Qb p) L} (a : Ac b.j k τ) (h : ∀ σ, IsIsometryFixingField k' σ → IsIsometryFixingField k σ) : Ac b.j k' τ :=
  ⟨⟨a.ff.1, a.ff.2.1, fun c n => (b.ok.2.2.2 c).2 (have := k'.2; isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨c, n⟩ : k'.1)))⟩, fun σ σ' g g' => a.mul σ σ' (h _ g) (h _ g'), fun σ g => a.cst σ (h _ g), a.smooth₅⟩
end ProPGrothendieck.AbsoluteGenusZero.N
