import AnabelianGeometry.CoveringTowers.Metabelian.Coordinates
import AnabelianGeometry.CoveringTowers.Metabelian.Existence
import AnabelianGeometry.CoveringTowers.Metabelian.Family
import AnabelianGeometry.CoveringTowers.Metabelian.NormalForm
import AnabelianGeometry.CoveringTowers.Metabelian.Order
import AnabelianGeometry.CoveringTowers.Metabelian.Sections
import AnabelianGeometry.CoveringTowers.Metabelian.Symmetry
import AnabelianGeometry.CoveringTowers.Metabelian.Uniqueness


namespace MainClauses.AnabelianReciprocity.Tower

open Metabelian

theorem Metabelian.TraceFamily.hasModule {p n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}}
    {ρ : FullRepresentation p (n + 1) G} {T : Type} [CommGroup T] [TopologicalSpace T]
    [IsTopologicalGroup T] (F : TraceFamily ρ T) : F.HasModule := by
  obtain ⟨O, _, ⟨o⟩⟩ := F.exists_order
  obtain ⟨c⟩ := Coordinates.nonempty F
  exact o.hasModule (HasNormalForm.hasMonad c.total.toRingEquiv (c.isDatum o).hasNormalForm
    (fun a ha => (c.constantCoeff_constantCoeff a).symm.trans ha) c.total_coordinate)

theorem metabelianTheorem : MetabelianTheorem := by
  intro p g _ G ρ X hg hp hX
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  have h : Standing ρ X := ⟨hg, hp, le_rfl, hX⟩
  refine ⟨lefschetzStep h, fun V hV hu => ?_⟩
  obtain ⟨F, s, hF⟩ := exists_traceFamily h hV hu
  obtain ⟨L, hL⟩ := Metabelian.exists_lift h hV hF F.hasModule
  rw [show 2 * (n + 1) - 2 = n + n by omega]
  exact ⟨⟨L, hL, fun _ => isomorphic_of_agree h hF hL⟩, hF.isIrreducibleCharacter hV F.isIrreducible⟩

end MainClauses.AnabelianReciprocity.Tower
