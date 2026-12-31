import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.StabiliserStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.KummerTransport
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Converse

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p}

theorem one_le_vertex_valence {k n : ℕ} {S : NodalGraphShape k n} (h : S.IsStableConnectedWithLeg) (v : Fin (S.r + 1)) : 1 ≤ S.nv v := by
  by_contra hv
  have h0 : S.nv v = 0 := by omega
  have hb : ∀ b : GraphFlag k n, S.vx b ≠ v := fun b hb => by
    have := (S.ev v).symm ⟨b, hb⟩
    rw [h0] at this
    exact this.elim0
  by_cases h1 : v = 0
  · have := h.2.2 {w | w = v} h1.symm (fun e => iff_of_false (hb _) (hb _)) (S.vx (Sum.inr ⟨0, h.1⟩))
    exact hb _ this
  · exact h.2.2 {w | w ≠ v} (Ne.symm h1) (fun e => iff_of_true (hb _) (hb _)) v rfl

theorem as_grp (hFl : Flow_Cut) (hEx : GraphFundamentalGroupExists p) (hND : CupProductNondegenerateOnGraph p) (hT : Type_Cut p) (hI : Inj_Cut p)
    (hC : Cls_Cut p) (hG : ImageGraphProperty p) : GroupProperty p := by
  intro hp k n S D _ _ _ _ _ _ y α β hS hV
  refine ⟨hEx k n S D y hS, fun F _ _ _ _ _ _ i t hP hU => ?_⟩
  obtain ⟨g, α', β', x, hM, hcnt, hx⟩ := hT hFl hND k n S D y α β F i t hS hV hP hU
  have hfree : IsFreeProP p (⊤ : Subgroup F) := CurveSurfaceGroup.freeP_of_markSys hM
  have hi := hI hFl k n S D y α β F i t hS hV hP hU hfree
  obtain ⟨a1, a2, a3, a4⟩ := hG k n S D y α β F i t g x hS hV hP hU hi hx
  exact ⟨hi, g, α', β', x, hM, a1, hC hp F g n α' β' x k _ hP hM a1 a2 a3, a2, hcnt, a3, a4⟩

theorem parameter_symm_of_identifiesCurve {Γ : Subgroup (padicAbsGaloisGroup p)} {F E J : Type} [Group F] [Group E] {C : Cv p F E J} {X : MarkedFunctionFieldAction p Γ J}
    {pr : E →* Γ} {ψ : C.M ≃+* X.M} (h : IdentifiesCurve C X pr ψ) {c : J} {s : X.M} (hs : X.Par c s) : C.Par c (ψ.symm s) := by
  refine ⟨as_unif ψ.symm (fun z => ?_) hs.1, fun e => ψ.injective ?_⟩
  · rw [h.2.2, ψ.apply_symm_apply]
  · rw [h.2.1, ψ.apply_symm_apply, hs.2]

end
end AbsoluteGrothendieck.NodalDataConverse
