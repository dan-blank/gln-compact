import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.InducedIsomorphism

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

theorem as_tau_val (I : CuspidalGraphOfGroups.Iso G G') (v : Fin (G.r + 1)) (b : FlagAtVertex G v) : (as_tau I v b).1 = I.τ b.1 := rfl

theorem as_nu (hS : Stab_Cut p) (hp : p ≠ 2) (hH' : Hyp p π' α' β' x') (hG' : G'.Good p x' g')
    (hN' : Nodes π' x' G'.c) (Θ : E ≃* E') {v : Fin (G.r + 1)} {w w1 : Fin (G'.r + 1)} {f f1 : π'.ker}
    (h0 : ∀ γ : E, γ ∈ VertexStabiliser₂ G v ↔ (f : E')⁻¹ * Θ γ * f ∈ VertexStabiliser₂ G' w)
    (h1 : ∀ γ : E, γ ∈ VertexStabiliser₂ G v ↔ (f1 : E')⁻¹ * Θ γ * f1 ∈ VertexStabiliser₂ G' w1) : w1 = w ∧ f1⁻¹ * f ∈ G'.D w := by
  refine (hS hp Γ E' π' g' n α' β' x' k' G' hH' hG' hN').1.1 w1 w _ fun d hd => as_kerEv hS hp hH' hG' hN' ?_
  have h2 := (h0 (Θ.symm (f1 * d * (f1 : E')⁻¹))).1 ((h1 _).2 (by
    rw [MulEquiv.apply_symm_apply, show (f1 : E')⁻¹ * (f1 * d * (f1 : E')⁻¹) * f1 = d by group]
    exact (inc G' w1 ⟨d, hd⟩).2))
  rw [MulEquiv.apply_symm_apply] at h2
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  rwa [show ((f1 : E')⁻¹ * f)⁻¹ * d * ((f1 : E')⁻¹ * f) = (f : E')⁻¹ * (f1 * d * (f1 : E')⁻¹) * f by group]

theorem vertex_fieldIso_unique (hC' : HasCurveVertexStabilisers C' ε h') {v : Fin (G.r + 1)} {w : Fin (G'.r + 1)} {ψ ψ1 : (C v).M ≃+* (C' w).M}
    {T T1 : Fx (C v).π ≃+* Fx (C' w).π} {Θ : E ≃* E'} {Θ0 : VertexStabiliser₂ G v ≃* VertexStabiliser₂ G' w} {f f1 : π'.ker}
    (hf : f1⁻¹ * f ∈ G'.D w) (e0 : ∀ γ : VertexStabiliser₂ G v, (Θ0 γ : E') = (f : E')⁻¹ * Θ γ * f)
    (o : (C v).OverT (C' w) ψ T) (s1 : ProPCurveIsomorphisms.Semi p 1 ψ1) (o1 : (C v).OverT (C' w) ψ1 T1)
    (c1 : ∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G' w), (γ' : E') = (f1 : E')⁻¹ * Θ γ * f1 → (C v).ConjugatesAction (C' w) T1 γ γ')
    (u : ∀ T1 : Fx (C v).π ≃+* Fx (C' w).π, (C v).SemiT (C' w) 1 T1 →
      (∀ γ : VertexStabiliser₂ G v, (C v).ConjugatesAction (C' w) T1 γ (Θ0 γ)) → T1 = T) : ψ1 = ψ := by
  obtain ⟨d, hd⟩ : ∃ d : G'.D w, (d : π'.ker) = f1⁻¹ * f := ⟨⟨_, hf⟩, rfl⟩
  refine fieldIso_eq_of_conj_lift (hC' w) d o s1 o1 (fun γ => c1 γ _ ?_) u
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, as_inc_val, hd, e0, Subgroup.coe_mul, Subgroup.coe_inv]
  group

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
