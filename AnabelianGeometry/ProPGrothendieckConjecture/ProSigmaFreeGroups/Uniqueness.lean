import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck.L0 (Qb)

example (p : ℕ) [Fact p.Prime] (P : Set ℕ) (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (r : ℕ) :
    (∀ (_ : k →+* Qb p) (a : Fin r → Q) (T A B : BranchedGaloisCover k Q) (α : A.KK →ₐ[k] T.KK) (β : B.KK →ₐ[k] T.KK), p ∈ P \ {2} → FeS P a →
      (∀ (U : OpenNormalSubgroup Q), ∀ q ∉ P, q.Prime → ¬ q ∣ U.toSubgroup.index) → Max A r → Max B r →
      (∀ d x, T.af d (α x) = α (A.af d x)) → (∀ d y, T.af d (β y) = β (B.af d y)) → ∀ x, ∃ y, β y = α x) ↔ ProSigmaFreeGroups.ProSigmaFreeSolutionUnique p P k Q r := by
  constructor
  · rintro h ⟨h2, hp, ⟨a, ha⟩, hU⟩ ⟨ι⟩ T _ _ ⟨A, α, hA, hα, rfl⟩ ⟨B, β, hB, hβ, rfl⟩
    have u : ∀ (U : OpenNormalSubgroup Q), ∀ q ∉ P, q.Prime → ¬ q ∣ U.toSubgroup.index := fun U q n x y => n (hU U q x y)
    apply le_antisymm <;> rintro _ ⟨x, rfl⟩
    · exact h ι a T A B α β ⟨hp, h2⟩ ha u hA hB (fun d x => (hα d x).symm) (fun d x => (hβ d x).symm) x
    · exact h ι a T B A β α ⟨hp, h2⟩ ha u hB hA (fun d x => (hβ d x).symm) (fun d x => (hα d x).symm) x
  · intro h ι a T A B α β hp ha u hA hB hα hβ x
    exact (h ⟨hp.2, hp.1, ⟨a, ha⟩, fun U q x y => by_contra fun n => u U q n x y⟩ ⟨ι⟩ T _ _
      ⟨A, α, hA, fun d x => (hα d x).symm, rfl⟩ ⟨B, β, hB, fun d x => (hβ d x).symm, rfl⟩).le ⟨x, rfl⟩

end ProPGrothendieck.ProSigmaFreeGroups
