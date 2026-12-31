import ArtinConjecture.AllFieldsProofs.RankInduction.EquationCountObstructions.LocalDataLift
import ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Surjectivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LocalCocycleObstruction
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.ErasingSubstitution ArtinAllFieldsProofs.LocalErasingSmoothness ArtinAllFieldsProofs.ErasingExistenceDerivation

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}

theorem cloc_symmetrisation_eq (O : Type) [CommRing O] [IsScal p O] {𝔠 : Cond F} (od : ∀ v ∈ 𝔠.tie, Odd n) {C : WildPrime F → Set ℕ} (l : 𝔠.cut ≤ C)
    (h : ∀ v, ∀ j ∈ C v, j ∈ 𝔠.cut v ∨ v ∈ 𝔠.tie ∧ j < n / 2 ∧ n / 2 + 1 + j ∈ 𝔠.cut v) :
    conditionLocalIdeal O (n := n) { 𝔠 with cut := C } = conditionLocalIdeal O 𝔠 := by
  refine congrArg (locs O F n ⊔ ·) (le_antisymm ?_ (Ideal.span_mono fun r hr => ?_))
  · let f := Ideal.Quotient.mkₐ O (𝔠.ideal O (uL O F n))
    have H : Holds O 𝔠 ((uL O F n).map f) := (holds_iff f).2 Ideal.mk_ker.ge
    refine ((holds_iff (𝔠 := { 𝔠 with cut := C }) f).1 fun r hr => ?_).trans Ideal.mk_ker.le
    cases hr with
    | w => exact H _ .w
    | tri v g i k a => exact H _ (.tri v g i k a)
    | chr v g i => exact H _ (.chr v g i)
    | tors v g j a => exact H _ (.tors v g j a)
    | wt v g i k a b => exact H _ (.wt v g i k a b)
    | zero j a => exact H _ (.zero j a)
    | half v g i k a b => exact H _ (.half v g i k a b)
    | tie v g i k a => exact H _ (.tie v g i k a)
    | modp c a b => exact H _ (.modp c a b)
    | cut v g i k a =>
      obtain ⟨j, hj, e⟩ := a
      have P := H.pat od v g
      obtain m | ⟨t, lt, m⟩ := h v j hj
      · exact P.cut i k ⟨j, m, e⟩
      by_cases a : i.1 ≤ n / 2 ∧ k.1 ≤ n / 2
      · rw [← P.tie t]
        exact P.cut _ _ ⟨_, m, by rw [tw_lo (od v t) a.1, tw_lo (od v t) a.2]; omega⟩
      · exact P.half t i k (across_singleton.2 (by omega))
  · cases hr with
    | w => exact .w
    | tri v g i k a => exact .tri v g i k a
    | chr v g i => exact .chr v g i
    | tors v g j a => exact .tors v g j a
    | wt v g i k a b => exact .wt v g i k a b
    | zero j a => exact .zero j a
    | half v g i k a b => exact .half v g i k a b
    | tie v g i k a => exact .tie v g i k a
    | modp c a b => exact .modp c a b
    | cut v g i k a => exact .cut v g i k (across_mono (l v) a)

theorem symGoal (O : Type) [CommRing O] [IsScal p O] : SymGoal (F := F) (n := n) O := by
  intro 𝔠 hv
  have od (v) (t : v ∈ 𝔠.tie) : Odd n := (hv.tie v t).1
  let C (v : WildPrime F) : Set ℕ := 𝔠.cut v ∪ {j | v ∈ 𝔠.tie ∧ j < n / 2 ∧ n / 2 + 1 + j ∈ 𝔠.cut v}
  refine ⟨{ 𝔠 with cut := C }, ⟨hv.gap, hv.tie⟩, rfl, ?_, cloc_symmetrisation_eq O od (fun _ => Set.subset_union_left) fun _ _ h => h, fun Z => ?_⟩
  · rintro v t i k hi hk ⟨j, hj, e⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = n / 2 + 1 + j' := ⟨j - (n / 2 + 1), by omega⟩
    refine ⟨j, .inr ⟨t, by omega, hj.resolve_right fun h => ?_⟩, by omega⟩
    have := h.2.1; omega
  · refine cloc_symmetrisation_eq O (𝔠 := { 𝔠 with cut := 𝔠.cut ⊔ Z }) od (C := C ⊔ Z) (sup_le_sup_right (fun _ => Set.subset_union_left) _) ?_
    rintro v j ((h | h) | h)
    exacts [.inl (.inl h), .inr ⟨h.1, h.2.1, .inl h.2.2⟩, .inl (.inr h)]

end ArtinAllFieldsProofs.LocalCocycleObstruction
