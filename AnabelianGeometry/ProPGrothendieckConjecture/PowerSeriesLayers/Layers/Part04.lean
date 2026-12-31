import AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Layers.ContinuousAutomorphismTrace

noncomputable section
namespace ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.IR (SurfacePowerSeriesRing IsUniversalSurfaceCharacter IsSurfaceFoxVector ContinuousTwistedCocycles ActsIrreduciblyOnLayer cs IsSurfaceCohomologyMatrix HomologyTrivialStabilizer₂ symplecticRow mu_eq_symplecticRow_dotProduct)
open scoped MvPowerSeries.WithPiTopology
theorem _root_.ProPGrothendieck.PowerSeriesLayers.le_of (fe : FourthLayerStatement) : LayerMatrixDataExists := by
  intro p _ Y O c
  obtain ⟨h, x, χ, u⟩ := layer_property_of_as IR.universalStatement_holds _ le_rfl inner_le_homologyTrivialAutomorphisms_top O c.1
  obtain ⟨Φ⟩ := fe p h Y.odd u.2.1.1
  choose α a _ using (fx c u).1
  have A : ∀ (k : HomologyTrivialAutomorphisms p O) (J : Matrix _ _ (SurfacePowerSeriesRing p h)), (∀ i, IsSurfaceFoxVector x χ (rt c k (x i)) (J i)) → ∀ z ∈ ContinuousTwistedCocycles χ, (Φ.π * J.map (ge p h) * Φ.s) *ᵥ pc Φ x z = pc Φ x (z ∘ rt c k) := fun k J f z m =>
    cocycle_class_semilinear_action c u Φ (γ := .id _) (τ := .id _) (fun _ => rfl) f (character_rt_eq c u k) m
  obtain ⟨M, hM⟩ : ∃ M : HomologyTrivialAutomorphisms p O → Matrix _ _ _, ∀ k, ∀ z ∈ ContinuousTwistedCocycles χ, M k *ᵥ pc Φ x z = pc Φ x (z ∘ rt c k⁻¹) := ⟨_, fun k => A k⁻¹ (of fun i => α _) fun _ => a _⟩
  have ex : ∀ {M M' : Matrix (Fin (2 * h - 2)) _ (LayerCoefficientField p h)}, (∀ z ∈ ContinuousTwistedCocycles χ, M *ᵥ pc Φ x z = M' *ᵥ pc Φ x z) → M = M' := fun e => matrix_eq_of_mulVec_pc_eq c u Φ (.refl _) e
  let ρ : HomologyTrivialAutomorphisms p O →* Matrix _ _ (LayerCoefficientField p h) := ⟨⟨M, ex fun z m => by rw [hM _ z m, inv_one, map_one, one_mulVec]; rfl⟩, fun k k' => ex fun z m => by
    rw [← mulVec_mulVec, hM _ z m, hM _ z m, hM _ _ (comp_rt_mem_zc c u _ (ev := .id _) m), _root_.mul_inv_rev, map_mul]; rfl⟩
  refine ⟨⟨h, x, χ, Φ, ρ.toHomUnits, u, fun k y J f => ex fun z m => (hM _ z m).trans ?_⟩⟩
  rw [inv_inv, A k J (fun i => (Subtype.ext (f i).1 : y i = rt c k (x i)) ▸ (f i).2) z m]
end ProPGrothendieck.PowerSeriesLayers.CharacteristicOpenLayers
