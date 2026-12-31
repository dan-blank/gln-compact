import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Splittings
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.MovingPart.InverseCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.BoundedSections
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.OpenSubgroupChain
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrbits.CocycleRank

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Filter
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem i3_gen : IR.ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ∃ f : ℕ, ∀ U : Subgroup Q, IsOpen (U : Set Q) → HasFreeFiniteRankHomology p U ∧ ∃ r : Fa p U → ℕ, (∀ M n, HoldsOffThinSet (fun ψ => finrank ℂ_[p] (M ψ) = n) → r M = n) ∧ r (sat TwistedCoboundaries) = 1 ∧
    ∀ M, sat M = M → sat TwistedCoboundaries ≤ M ∧ (∀ M', sat M' = M' → M ≤ M' → r M' ≤ r M → M = M') ∧ (r M ≤ 1 → M = sat TwistedCoboundaries) ∧ (M ≠ sat ContinuousTwistedCocycles → r M < f * U.index + 1) ∧ r ContinuousTwistedCocycles = f * U.index + 1 := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5
  refine ⟨2 * (g - 1), fun U o => ?_⟩
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 U o
  have fv := fv_holds₂ (ub_of_uv h2 u)
  obtain ⟨ψ, gp⟩ := exists_general_point_univ fv
  obtain ⟨n, fd⟩ := h3_fd fv
  have := (fd ψ).1
  have ks := fun M => saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds p Q g a b G₀ h1 h2 h3 h4 h5 U (uc p U) M o fun _ _ => rfl
  have bl : ∀ {M : Fa p U}, sat M = M → ∀ χ, TwistedCoboundaries χ ≤ M χ := fun r χ => r ▸ le_sup_left
  have zl : ∀ {M : Fa p U}, sat M = M → M ψ ≤ ContinuousTwistedCocycles ψ := fun r => r ▸ h3_sz gp.2.1
  have le : ∀ {M M' : Fa p U}, sat M = M → sat M' = M' → M ψ ≤ M' ψ → M ≤ M' := fun r r' => ((ks _ fun χ _ => bl r χ).2.2.2 _ r r').1 ψ gp
  have b1 := finrank_coboundaries_of_ne_one (gp.2.2 _ (th_ne u.2.1))
  have z1 := gp.2.2 _ (th_rk h1 h2 h3 u)
  have sb := (ks TwistedCoboundaries fun _ _ => le_rfl).1
  have sz := (ks ContinuousTwistedCocycles fun χ c => le_sup_left.trans (h3_sz (M := TwistedCoboundaries) c)).1
  refine ⟨fv, fun M => finrank ℂ_[p] (M ψ), fun M n t => gp.2.2 _ t, by beta_reduce; rw [gp.2.2 _ ((ks TwistedCoboundaries fun _ _ => le_rfl).2.2.1 ⊥ bot_le fun Ψ => by
    rw [Submodule.bot_coe, Set.image_singleton, show vl Ψ ∘ (0 : U → Br p U) = 0 from funext fun _ => map_zero _, Submodule.span_zero_singleton, sup_bot_eq]), b1], fun M r => ?_⟩
  have := Submodule.finiteDimensional_of_le (zl r)
  have l0 : sat TwistedCoboundaries ≤ M := (i1_sat fun χ _ _ o => bl r χ o).trans r.le
  refine ⟨l0, fun M' r' l k => ?_, fun k => (le r sb ((Submodule.eq_of_le_of_finrank_le (bl r ψ) (k.trans b1.ge)).ge.trans le_sup_left)).antisymm l0, fun n => lt_of_not_ge fun k => n ?_, z1⟩
  · have := Submodule.finiteDimensional_of_le (zl r')
    exact l.antisymm (le r' r (Submodule.eq_of_le_of_finrank_le (l ψ) k).ge)
  · exact (r.ge.trans (i1_sat fun _ _ o _ => o)).antisymm (le sz r ((h3_sz gp.2.1).trans (Submodule.eq_of_le_of_finrank_le (zl r) (z1.le.trans k)).ge))
end ProPGrothendieck.VirtuallySolubleAction
