import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.EquivalenceStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Classification.Instances
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.Examples.ExistenceEveryGenus

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.NodalDataConverse.In (in_sh)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ex_inst (hEx : NodalExtensionExistsOfDatum p) (hB : ClosedNodalConverse p) (hp : p ≠ 2) (Γ : Subgroup (padicAbsGaloisGroup p))
    (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) {k r g : ℕ} (vx : GraphFlag k 0 → Fin (r + 1)) (hS : IsStableConnectedShape (in_sh r vx)) (hg : g + r = k) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (α β : Fin g → π.ker) (G : CuspidalGraphOfGroups π.ker k 0),
      IsClosedSurfaceExtensionInertiaOnH2 p π α β ∧ LeglessNodalConclusion p π g G ∧ Can p π (nl π.ker) G := by
  obtain ⟨ε, hε⟩ := NodalCurveGraphOfGroups.in_eps p
  obtain ⟨δ, hδ, -⟩ := NodalCurveGraphOfGroups.in_inst p Γ k 0 (in_sh r vx) (fun _ => 1) (fun _ _ => 0) (fun _ => rfl)
    fun _ => ⟨continuous_const, fun _ _ => by rw [mul_zero, add_zero]⟩
  obtain ⟨E, i1, i2, i3, i4, i5, i6, π, g', α, β, A, -, h1, h2, -⟩ := hEx hp Γ k _ δ ε hΓ hS hδ hε
  have h4 : (∑ _v : Fin (r + 1), 0) + k = g' + r := h2.2.2.2.1
  rw [Finset.sum_const_zero] at h4
  obtain rfl : g' = g := by omega
  obtain ⟨h5, h6⟩ := hB hp Γ E π g' α β k _ h1 h2
  exact ⟨E, i1, i2, i3, i4, i5, i6, π, α, β, A.gr, h5, h2, h6⟩

theorem closedProfiniteNodalExistsGenus_of_converse (hEx : NodalExtensionExistsOfDatum p) (hB : ClosedNodalConverse p) : ClosedProfiniteNodalExistsGenus p := fun hp Γ g hΓ hg =>
  ex_inst p hEx hB hp Γ hΓ (ClosedProPSurfaceNodal.bouquetFlagVertex g) (ClosedProPSurfaceNodal.ok0_nodal_shape_of_two_le_genus hg) rfl

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
