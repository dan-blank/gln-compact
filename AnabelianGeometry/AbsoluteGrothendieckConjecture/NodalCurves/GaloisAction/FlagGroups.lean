import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GaloisAction.CurveTransport
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.VertexCuspGroups

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}

theorem ac_same (hH : Hyp p π α β x) {a a' : E} (hae : π a' = π a) {y y' : π.ker} (hy : MaxCyc y')
    (h1 : ∀ d : π.ker, d ∈ Cyc y ↔ MulAut.conjNormal a d ∈ Cyc y')
    (h2 : ∀ d : π.ker, d ∈ Cyc y ↔ MulAut.conjNormal a' d ∈ Cyc y') : ∃ c ∈ Cyc y', a' = (c : E) * a := by
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  obtain ⟨c, hc⟩ : ∃ c : π.ker, a' = (c : E) * a :=
    ⟨⟨a' * a⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hae, mul_inv_cancel]⟩, by simp⟩
  refine ⟨c, as_norm hH.2.2.2.1 hH.2.2.2.2.1 hy ?_, hc⟩
  obtain ⟨d, rfl⟩ := (MulAut.conjNormal a : MulAut π.ker).surjective y'
  have := (h2 d).1 ((h1 d).2 (grp_self _))
  rwa [hc, map_mul, MulAut.mul_apply, conjNormal_coe_ker_apply₂] at this

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
