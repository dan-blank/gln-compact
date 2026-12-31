import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.StabiliserGluing.CompatibleMapsKey
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.VertexCurve

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {E' : Type} [Group E'] {π' : E' →* Γ}

theorem ex_dec {Γ E : Type} [Group Γ] [Group E] {π : E →* Γ} {A B : Subgroup E} (h : A.map π = B.map π)
    (x : E) (hx : x ∈ B) : ∃ (f : π.ker) (γ : A), x = f * γ := by
  obtain ⟨γ, hγ, e⟩ : π x ∈ A.map π := by rw [h]; exact ⟨x, hx, rfl⟩
  exact ⟨⟨x * γ⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, e, mul_inv_cancel]⟩, ⟨γ, hγ⟩,
    (inv_mul_cancel_right x γ).symm⟩

def stabiliserMapsAgreeOnEdges (G : CuspidalGraphOfGroups π.ker k n) (Θ : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v →* E') (s : Fin k → π'.ker) : Prop :=
  ∀ (e : Fin k) (γ : VertexStabiliser₂ G (G.vt e)) (η : VertexStabiliser₂ G (G.vo e)), (γ : E) ∈ St G (Sum.inl (e, true)) →
    (η : E) = (G.t e : E)⁻¹ * γ * G.t e → Θ _ γ = s e * Θ _ η * (s e : E')⁻¹

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
