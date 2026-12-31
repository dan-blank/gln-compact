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
variable {F1 A1 J1 F2 A2 J2 F3 A3 J3 F4 A4 J4 : Type} [Group F1] [Group A1] [Group F2] [Group A2] [Group F3] [Group A3]
  [Group F4] [Group A4] {C1 : Cv p F1 A1 J1} {C2 : Cv p F2 A2 J2} {C3 : Cv p F3 A3 J3} {C4 : Cv p F4 A4 J4}
  {T1 : Fx C1.π ≃+* Fx C3.π} {T : Fx C1.π ≃+* Fx C2.π} {T2 : Fx C2.π ≃+* Fx C4.π}

theorem tower_semilinear_symm_trans_trans {σ : padicAbsGaloisGroup p} (a1 : C1.SemiT C3 1 T1) (a : C1.SemiT C2 σ T) (a2 : C2.SemiT C4 1 T2) :
    C3.SemiT C4 σ ((T1.symm.trans T).trans T2) := fun s => by
  have h1 : T1.symm (C3.cs s) = C1.cs s := T1.symm_apply_eq.2 (a1 s).symm
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, h1, a, a2]
  rfl

theorem tower_over_symm_trans_trans {ψ1 : C1.M ≃+* C3.M} {A : C1.M ≃+* C2.M} {ψ2 : C2.M ≃+* C4.M} (a1 : C1.OverT C3 ψ1 T1)
    (a : C1.OverT C2 A T) (a2 : C2.OverT C4 ψ2 T2) :
    C3.OverT C4 ((ψ1.symm.trans A).trans ψ2) ((T1.symm.trans T).trans T2) := fun z => by
  obtain ⟨z, rfl⟩ := ψ1.surjective z
  rw [← a1]
  simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  rw [a, a2]

theorem tower_conj_symm_trans_trans {e1 : A1} {e2 : A2} {e3 : A3} {e4 : A4} (a1 : C1.ConjugatesAction C3 T1 e1 e3) (a : C1.ConjugatesAction C2 T e1 e2)
    (a2 : C2.ConjugatesAction C4 T2 e2 e4) : C3.ConjugatesAction C4 ((T1.symm.trans T).trans T2) e3 e4 := fun z => by
  obtain ⟨z, rfl⟩ := T1.surjective z
  rw [← a1]
  simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  rw [a, a2]
end

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
