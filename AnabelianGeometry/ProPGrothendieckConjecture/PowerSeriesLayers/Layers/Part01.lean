import AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Layers.Part03

noncomputable section
namespace ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.IR (SurfacePowerSeriesRing IsUniversalSurfaceCharacter IsSurfaceFoxVector ContinuousTwistedCocycles ActsIrreduciblyOnLayer cs IsSurfaceCohomologyMatrix HomologyTrivialStabilizer₂ symplecticRow mu_eq_symplecticRow_dotProduct)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h} {G : Subgroup (MulAut Y.Q)}
theorem exists_homologyTrivial_eq_restrict (c : IsOpenCharacteristicSubgroup O) (u : IsUniversalSurfaceCharacter x χ) (g : G ≤ ContinuousMulAut Y) {k} (m : k ∈ HomologyTrivialStabilizer₂ p (cs G) O) : ∃ k' : HomologyTrivialAutomorphisms p O, k'.1 ∈ G ∧ k = rt c k' := by
  obtain ⟨⟨_, ⟨n, m, rfl⟩, e⟩, t⟩ := m
  refine ⟨⟨n, mem_homologyTrivialAutomorphisms_iff.2 ⟨g m, fun l o => funext fun y => ?_⟩⟩, m, funext fun y => Subtype.ext (e y)⟩
  by_cases w : y ∈ O
  · exact (congrArg l (e ⟨y, w⟩).symm).trans ((character_eq_iff_forall_hom_eq c u _ _).2.1 ((character_eq_iff_forall_hom_eq c u _ _).1.2 fun l k => t l k _) l o)
  · rw [o.2.1 y w]; exact (hom_comp_continuousMulAut c ⟨n, g m⟩ o).2.1 y w
theorem ir_inf_tg_top (c : IsOpenCharacteristicSubgroup O) (g : G ≤ ContinuousMulAut Y) (i : ActsIrreduciblyOnLayer p (cs G) O) : ActsIrreduciblyOnLayer p (cs (G ⊓ HomologyTrivialAutomorphisms p ⊤)) O := by
  obtain ⟨h, x, χ, u⟩ := layer_property_of_as IR.universalStatement_holds _ le_rfl inner_le_homologyTrivialAutomorphisms_top O c.1
  refine i.imp fun ψ i => ⟨i.1, i.2.1, fun W a b s => i.2.2 W a b fun k m => ?_⟩
  obtain ⟨k, m', rfl⟩ := exists_homologyTrivial_eq_restrict c u g m
  exact s _ (rt_mem_to c u ⟨m', homologyTrivialAutomorphisms_mono characteristicOpen_top le_top c k.2⟩)
theorem layer_property_of_ac {T} (H : IR.ForallCompactLayerPair T) (g : IsClosedOuterAutomorphismGroup G) (c : IsOpenCharacteristicSubgroup O) {U} (cu : IsOpenCharacteristicSubgroup U) (le : U ≤ O) (u : IsUniversalSurfaceCharacter x χ) (i : ActsIrreduciblyOnLayer p (cs G) O) : T p Y.Q (G ⊓ HomologyTrivialAutomorphisms p ⊤) (G ⊓ HomologyTrivialAutomorphisms p U) O U h x χ := by
  have i1 := le_inf (inner_le_and_le_continuousMulAut g).1 inner_le_homologyTrivialAutomorphisms_top
  obtain ⟨E, _, _, _, _, κ, a, e⟩ := (((characteristicOpenBasis_holds p Y).2.2 ⊤ characteristicOpen_top).2.2.2 G g).2.2
  rw [sup_eq_left.2 i1] at e
  exact layer_property_of_as H _ i1 inf_le_right E κ _ O U h x χ a.1 e c cu le u (fun k => ⟨fun m => ⟨⟨m.1, homologyTrivialAutomorphisms_mono characteristicOpen_top le_top cu m.2⟩, (mem_homologyTrivialAutomorphisms_iff.1 m.2).2⟩, fun m => ⟨m.1.1, mem_homologyTrivialAutomorphisms_iff.2 ⟨(inner_le_and_le_continuousMulAut g).2 m.1.1, m.2⟩⟩⟩) (ir_inf_tg_top c (inner_le_and_le_continuousMulAut g).2 i)
theorem sc_up (c : IsOpenCharacteristicSubgroup O) (u : IsUniversalSurfaceCharacter x χ) {U} (cu : IsOpenCharacteristicSubgroup U) (le : U ≤ O) (k : HomologyTrivialAutomorphisms p O) (s : IsScalarOnTwistedCohomology p U k.1) : IsScalarOnTwistedCohomology p O k.1 := fun ψ cψ => by
  obtain ⟨t, ht⟩ := s (ψ.comp (Subgroup.inclusion le)) (cψ.comp (continuous_inclusion le))
  obtain ⟨e, -, rfl⟩ := (fx c u).2.2.1 ψ cψ
  refine ⟨t, fun z m y y' e1 e2 => ?_⟩
  obtain rfl : y' = rt c k y := Subtype.ext e1
  have pw : ∀ z ∈ ContinuousTwistedCocycles (e.toMonoidHom.comp χ), ∀ n : ℕ, z (y ^ (n + 1)) = (n + 1) * z y := fun z m n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', (IR.mem_Zc_iff_continuous_cocycle.1 m).2, e2, ih]; push_cast; ring
  obtain ⟨n, n0, w⟩ := power_mem_aux cu.1 y.1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0
  have : z (rt c k (y ^ (n + 1))) = t * z (y ^ (n + 1)) := ht (z ∘ Subgroup.inclusion le) (IR.mem_Zc_iff_continuous_cocycle.2 ⟨(IR.mem_Zc_iff_continuous_cocycle.1 m).1.comp (continuous_inclusion le), fun a b => (IR.mem_Zc_iff_continuous_cocycle.1 m).2 (Subgroup.inclusion le a) (Subgroup.inclusion le b)⟩)
    ⟨_, w⟩ ⟨_, cu.2 _ (mem_homologyTrivialAutomorphisms_iff.1 k.2).1 _ w⟩ rfl ((map_pow (e.toMonoidHom.comp χ) y (n + 1)).trans (by rw [e2, one_pow]))
  rw [pw z m, show z (rt c k _) = _ from pw _ (comp_rt_mem_zc c u k m) n, mul_left_comm] at this
  exact mul_left_cancel₀ (Nat.cast_add_one_ne_zero n) this
theorem compact_range_of_continuousActionWithInner {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {κ : E →* MulAut Y.Q} (a : IsContinuousActionWithInner κ) : IsClosedOuterAutomorphismGroup κ.range := ⟨E, _, _, ‹_›, ‹_›, κ, a, rfl⟩
end ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
