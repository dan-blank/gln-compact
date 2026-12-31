import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.StableIdeal
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.SplittingUniqueness.TrivialStepRank

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {G : Subgroup (MulAut Q)} {U O W : Subgroup Q}
theorem h6_a2 {M : Fa p O} (h : A2 G U M) (l : W ≤ U) (l' : O ≤ W) (o : IsOpen (W : Set Q)) : A2 G W M := ev_mono₃ h fun N t => holdsOffThinSubset_mono t fun ψ _ _ r S' S s c => by
  obtain ⟨l₁, l₂, h1, h2, k⟩ := r S' S s c
  obtain ⟨m₁, g1, e1⟩ := exists_extension_of_additive_on_open o (fun y : W => l₁ y) (h1.1.comp continuous_subtype_val) fun s t => h1.2.2 _ (l s.2) _ (l t.2)
  obtain ⟨m₂, g2, e2⟩ := exists_extension_of_additive_on_open o (fun y : W => l₂ y) (h2.1.comp continuous_subtype_val) fun s t => h2.2.2 _ (l s.2) _ (l t.2)
  exact ⟨m₁, m₂, g1, g2, fun x y w => k x y (by rwa [show (x • l₁ + y • l₂) ∘ ((↑) : O → Q) = (x • m₁ + y • m₂) ∘ (↑) from funext fun z => by simp [e1 ⟨z, l' z.2⟩, e2 ⟨z, l' z.2⟩]])⟩
variable [CompactSpace Q]
theorem h6_tr [IsDomain (Br p U)] (tr : ∀ ζ ∈ FiniteOrderCharacters₂ p U, ∀ R, HoldsOffThinSet R → HoldsOffThinSet fun ψ => R (ψ * ζ)) (h : IsOpenAbelianQuotient O U) {R : Pt p U → Prop} (t : HoldsOffThinSet R) : HoldsOffThinSet fun ψ => ∀ ζ : Pt p U, ζ.comp (Subgroup.inclusion h.2.1) = 1 → R (ψ * ζ) := by
  have : Finite (charactersTrivialOnSubgroup p h.2.1) := Nat.finite_of_card_ne_zero ((card_characters_eq_relIndex_and_separate h).1.trans_ne (relIndex_ne_zero_of_isOpen₃ h.1))
  refine holdsOffThinSet_forall_finite (T := {ζ : Pt p U | ζ.comp (Subgroup.inclusion h.2.1) = 1}) this fun ζ z => tr ζ ((IsLocallyConstant.iff_exists_open _).2 fun x =>
    ⟨{y | x.1⁻¹ * y.1 ∈ O}, h.1.preimage (show Continuous fun y : U => x.1⁻¹ * y.1 by fun_prop), by simp, fun y m => ?_⟩) R t
  have : ζ (x⁻¹ * y) = 1 := DFunLike.congr_fun z ⟨_, m⟩
  rw [← mul_inv_cancel_left x y, map_mul, this, mul_one]
theorem isRisingFamily_saturation {F : ∀ U : Subgroup Q, Fa p U} (na : IsNaturalFamily W F (W.map MulAut.conj)) (h : ∀ U ≤ W, IsOpen (U : Set Q) → IsDomain (Br p U) ∧ (∀ ζ ∈ FiniteOrderCharacters₂ p U, ∀ R, HoldsOffThinSet R → HoldsOffThinSet fun ψ => R (ψ * ζ)) ∧ IsRationalStableFamily G (sat (F U)) ∧
    HoldsOffThinSet (fun ψ => sat (F U) ψ = F U ψ) ∧ ∀ O (a : IsOpenAbelianQuotient O U), HoldsOffThinSet fun ψ => (∀ ζ : Pt p U, ζ.comp (Subgroup.inclusion a.2.1) = 1 → Continuous (ψ * ζ : Pt p U)) → up a.2.1 (F U) ψ ≤ sat (F O) (ψ.comp (Subgroup.inclusion a.2.1))) :
    IsRisingFamily G W fun U => sat (F U) := by
  refine ⟨fun U l o k m ψ _ c n => (h6_inv o m).elim fun _ i => h6_sat i (na U l o k m) ψ n, fun U l o => ?_⟩
  obtain ⟨_, tr, r, t, u⟩ := h U l o
  exact ⟨r, fun O a => holdsOffThinSubset_mono (Th_and_of_isDomain (h6_tr tr a (Th_and_of_isDomain t (Th_of_forall_continuous fun _ c => c))) (u O a)) fun ψ _ _ k => (iSup₂_mono fun ζ z => map_mono (k.1 ζ z).1.le).trans (k.2 fun ζ z => (k.1 ζ z).2)⟩
end
end ProPGrothendieck.VirtuallySolubleAction
