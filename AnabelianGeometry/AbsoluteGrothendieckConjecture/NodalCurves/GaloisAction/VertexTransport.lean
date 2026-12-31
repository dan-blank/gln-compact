import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GaloisAction.CurveTransport

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}

omit [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] in
theorem ac_nat {e e0 : E} (he : π e = π e0) {I : CuspidalGraphOfGroups.Iso G G}
    (H : G.NatBy p G (MulAut.conjNormal e0) (chE π e0) I) : G.NatBy p G (MulAut.conjNormal e) (chE π e) I := by
  obtain ⟨c, rfl⟩ : ∃ c : π.ker, e = (c : E) * e0 :=
    ⟨⟨e * e0⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]⟩, by simp⟩
  obtain ⟨f, h1, h2⟩ := H
  have e1 : chE π ((c : E) * e0) = chE π e0 := by unfold chE; rw [he]
  have e2 : ∀ a z : π.ker, (c * a)⁻¹ * (MulAut.conjNormal ((c : E) * e0) : MulAut π.ker) z * (c * a) =
      a⁻¹ * (MulAut.conjNormal e0 : MulAut π.ker) z * a := fun a z => by
    rw [map_mul, MulAut.mul_apply, conjNormal_coe_ker_apply₂]
    group
  refine ⟨fun v => c * f v, fun v d => (h1 v d).trans (by rw [e2]), fun b => (h2 b).imp fun d hd => ⟨hd.1, ?_⟩⟩
  rw [e1, mul_assoc c, e2]
  exact hd.2

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
