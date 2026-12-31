import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.KummerTransport

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {G' : CuspidalGraphOfGroups π'.ker k' n}
  {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ℤ_[p]ˣ}

theorem chE_coe_ker_eq_one (d : π.ker) : chE π (d : E) = 1 := by
  unfold chE
  rw [show π d = 1 from d.2, OneMemClass.coe_one, map_one, Units.val_one]

def IsFlagLocalIso (C : Cvs G) (C' : Cvs G') {v : Fin (G.r + 1)} {v' : Fin (G'.r + 1)} (b : FlagAtVertex G v) (b' : FlagAtVertex G' v')
    (ψ : (C v).M ≃+* (C' v').M) (Θ : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' v') : Prop :=
  ∃ (T : Fx (C v).π ≃+* Fx (C' v').π) (φ : G.D v ≃* G'.D v'),
    towerIsoInducesGroupIsos (C v) (C' v') (inc G v) (inc G' v') ψ T Θ φ ∧ ProPCurveIsomorphisms.Semi p 1 ψ ∧ (∀ γ : VertexStabiliser₂ G v, π' (Θ γ) = π γ) ∧
    (∀ z : (C v).M, z ∈ ((C v).b b).1 ↔ ψ z ∈ ((C' v').b b').1) ∧
    ∀ d : G.D v, d ∈ Cyc (yAt G v b) ↔ φ d ∈ Cyc (yAt G' v' b')

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
