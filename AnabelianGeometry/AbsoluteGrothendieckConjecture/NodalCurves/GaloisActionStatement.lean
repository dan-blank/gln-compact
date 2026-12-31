import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodalDataFieldStatements

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {p} {Γ : Subgroup (padicAbsGaloisGroup p)} {E E' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] {π : E →* Γ} {π' : E' →* Γ} {k k' n : ℕ}
  {G : CuspidalGraphOfGroups π.ker k n} {G' : CuspidalGraphOfGroups π'.ker k' n}
def CarriesVertexGroupInducing (C : Cvs G) (e : E) (v w : Fin (G.r + 1)) (A : (C v).M ≃+* (C w).M) : Prop :=
  (∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal e d ∈ G.D w) ∧ ∃ T : Fx (C v).π ≃+* Fx (C w).π,
    (C v).SemiT (C w) (π e) T ∧ (C v).OverT (C w) A T ∧ ∀ (d : G.D v) (d' : G.D w),
      ((d' : π.ker) : E) = e * (d : π.ker) * e⁻¹ → (C v).ConjugatesAction (C w) T (inc G v d) (inc G w d')
def GraphFieldBijection.Eqv {C : Cvs G} {C' : Cvs G'} (δ : GraphFieldBijection C C') : Prop :=
  ∀ (e : E) (v w : Fin (G.r + 1)) (A : (C v).M ≃+* (C w).M), CarriesVertexGroupInducing C e v w A →
    ∃ (e' : E') (A' : (C' (δ.I.σ v)).M ≃+* (C' (δ.I.σ w)).M), π' e' = π e ∧ CarriesVertexGroupInducing C' e' (δ.I.σ v) (δ.I.σ w) A' ∧
      ∀ z : (C v).M, δ.ψ w (A z) = A' (δ.ψ v z)
end

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
