import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.EquivariantIsomorphisms.CurveTransport

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem valuationSubring_eq_of_commuting_square {M1 M2 N1 N2 : Type} [Field M1] [Field M2] [Field N1] [Field N2] {A : M1 ≃+* M2} {A' : N1 ≃+* N2}
    {ψ1 : M1 ≃+* N1} {ψ2 : M2 ≃+* N2} (hq : ∀ z : M1, ψ2 (A z) = A' (ψ1 z)) {V1 : ValuationSubring M1}
    {V2 : ValuationSubring M2} {W1 : ValuationSubring N1} {W2 W3 : ValuationSubring N2}
    (h1 : ∀ z : M1, z ∈ V1 ↔ A z ∈ V2) (h2 : ∀ z : M1, z ∈ V1 ↔ ψ1 z ∈ W1) (h3 : ∀ z : M2, z ∈ V2 ↔ ψ2 z ∈ W2)
    (h4 : ∀ z : N1, z ∈ W1 ↔ A' z ∈ W3) : W3 = W2 := by
  refine ValuationSubring.ext _ _ fun z => ?_
  obtain ⟨z, rfl⟩ := ψ2.surjective z
  obtain ⟨z, rfl⟩ := A.surjective z
  rw [← h3, ← h1, hq, ← h4, ← h2]

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {G' : CuspidalGraphOfGroups π'.ker k' n} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ℤ_[p]ˣ}

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
