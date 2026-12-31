import AbelianVarieties.PadicPeriodBound.JetGap.Gap.ModelSteps
import AbcConjecture.Foundations.JetTheory.Lifts.Induction
import AbcConjecture.Foundations.JetTheory.Lifts.WindowTowers.WindowProperties
import AbcConjecture.Foundations.WittJets.ExactJets.Lifts.LevelFiltration
import AbcConjecture.Foundations.JetTheory.WindowJets.DigitCone
import AbcConjecture.Foundations.JetTheory.IndependentCopies.Renamings
import AbcConjecture.Foundations.Preliminaries.ConeSums.FiniteSums

open Filter Topology Fintype MeasureTheory
open scoped NNReal
noncomputable section
namespace PeriodBoundJetGap.Gap.Bn
open AbcFoundations HCone JetTheory
variable {A : Arith} {d : Degree A} {C : ℝ}
theorem jetGap_lemma4 {I J : Finset Name} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : WOn I S) (le : I ⊆ J) : WOn J S :=
  PP.Word.mono (𝒰 := stepsOn LeveledPartitionParty.Plus A.F I) (𝒱 := stepsOn LeveledPartitionParty.Plus A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.mono_set le, e⟩) h
theorem word_on {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.Word S) : ∃ I, WOn I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, WOn I S) → (∃ I, WOn I T) →
      ∃ I, WOn I S ∧ WOn I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, jetGap_lemma4 a Finset.subset_union_left, jetGap_lemma4 b Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a
theorem jetGap_lemma3 {g : Ren} {I I' J : Finset Name} (h : ExchangesNames g I I') (hJ : Disjoint J (I ∪ I')) {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (w : WOn (J ∪ I) S) : WOn (J ∪ I') ((A.act.hom g).app ι S) := by
  obtain ⟨τ, hg, inv, rfl, fix⟩ := h
  have fj : ∀ n ∈ J, nameMap τ n = n := fun n a =>
    have := Finset.disjoint_left.1 hJ a
    fix n (fun k => this (Finset.mem_union_left _ k)) fun k => this (Finset.mem_union_right _ k)
  have inj : Function.Injective (nameMap τ) := Function.LeftInverse.injective inv
  have k : ∀ n, nameMap τ n ∈ J ∪ I.image (nameMap τ) ↔ n ∈ J ∪ I := fun n => by
    rw [Finset.mem_union, Finset.mem_union, inj.mem_finset_image]
    exact or_congr ⟨fun a => inj (fj _ a) ▸ a, fun a => (fj n a).symm ▸ a⟩ Iff.rfl
  have sur : Function.Surjective (nameMap τ) := Function.RightInverse.surjective inv
  refine (A.act.hom g).word (𝒰 := stepsOn LeveledPartitionParty.Plus A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
    .gen ⟨_, b, hx.move g.2, hI.move (Setoid.ext fun ω ω' => ?_) (Setoid.ext fun ω ω' => ?_), e ▸ A.act_F g x b hx⟩) w
  · rw [hg]
    refine FreshCopies.fine_iff.trans (Iff.trans ?_ (FreshCopies.fine_iff.trans sur.forall).symm)
    exact forall_congr' fun n => imp_congr (k n).symm Iff.rfl
  · rw [hg]
    refine FreshCopies.off_iff.trans (Iff.trans ?_ (FreshCopies.off_iff.trans sur.forall).symm)
    exact forall_congr' fun n => imp_congr (k n).symm.not Iff.rfl
variable {η x : ℝ} {N p : ℕ}
variable [Fact p.Prime]
end PeriodBoundJetGap.Gap.Bn
