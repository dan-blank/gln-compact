import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.EquivariantIsomorphisms.CurveTransport

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {G' : CuspidalGraphOfGroups π'.ker k' n} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ℤ_[p]ˣ}

section
variable {F1 A1 J1 F2 A2 J2 F3 A3 J3 : Type} [Group F1] [Group A1] [Group F2] [Group A2] [Group F3] [Group A3]
  {C1 : Cv p F1 A1 J1} {C2 : Cv p F2 A2 J2} {C3 : Cv p F3 A3 J3}
  {T1 : Fx C1.π ≃+* Fx C2.π} {T2 : Fx C2.π ≃+* Fx C3.π}

theorem tower_over_trans {ψ1 : C1.M ≃+* C2.M} {ψ2 : C2.M ≃+* C3.M} {ψ : C1.M ≃+* C3.M} (a1 : C1.OverT C2 ψ1 T1)
    (a2 : C2.OverT C3 ψ2 T2) (a : ∀ z : C1.M, ψ z = ψ2 (ψ1 z)) : C1.OverT C3 ψ (T1.trans T2) := fun z => by
  rw [RingEquiv.trans_apply, a1, a2, a]

theorem tower_conj_trans {e1 : A1} {e2 : A2} {e3 : A3} (a1 : C1.ConjugatesAction C2 T1 e1 e2) (a2 : C2.ConjugatesAction C3 T2 e2 e3) :
    C1.ConjugatesAction C3 (T1.trans T2) e1 e3 := fun z => by
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, a1, a2]
end

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
