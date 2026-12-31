import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.VertexCurve

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def as_res {A B : Type} [Group A] [Group B] (Θ : A ≃* B) (U : Subgroup A) (V : Subgroup B)
    (h : ∀ a : A, a ∈ U ↔ Θ a ∈ V) : U ≃* V where
  toFun a := ⟨Θ a, (h a).1 a.2⟩
  invFun b := ⟨Θ.symm b, (h _).2 (by simp)⟩
  left_inv a := Subtype.ext (by simp)
  right_inv b := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)

theorem as_res_val {A B : Type} [Group A] [Group B] (Θ : A ≃* B) (U : Subgroup A) (V : Subgroup B)
    (h : ∀ a : A, a ∈ U ↔ Θ a ∈ V) (a : U) : (as_res Θ U V h a : B) = Θ a := rfl

theorem as_prj {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] (π : E →* Γ) (A : Subgroup E) (a : A) :
    prj π A a = (π a : padicAbsGaloisGroup p) := rfl

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n}
  {Γ' : Subgroup (padicAbsGaloisGroup p)} {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ'} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {G' : CuspidalGraphOfGroups π'.ker k' n}

omit [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [CompactSpace E'] [T2Space E']
  [TotallyDisconnectedSpace E'] in
theorem as_NE_tr (Θ : E ≃* E') (φ : π.ker ≃* π'.ker) (hφ : ∀ y : π.ker, (φ y : E') = Θ y) {D : Subgroup π.ker}
    {D' : Subgroup π'.ker} (hD : ∀ d : π.ker, d ∈ D ↔ φ d ∈ D') (γ : E) : γ ∈ ExtensionNormaliser π D ↔ Θ γ ∈ ExtensionNormaliser π' D' := by
  have key : ∀ d : π.ker, φ (MulAut.conjNormal γ d) = MulAut.conjNormal (Θ γ) (φ d) := fun d => Subtype.ext (by
    rw [hφ, MulAut.conjNormal_apply, MulAut.conjNormal_apply, hφ, map_mul, map_mul, map_inv])
  rw [as_NE, as_NE, φ.surjective.forall]
  simp only [← key, ← hD]

def as_tau (I : CuspidalGraphOfGroups.Iso G G') (v : Fin (G.r + 1)) : FlagAtVertex G v ≃ FlagAtVertex G' (I.σ v) :=
  Equiv.subtypeEquiv I.τ fun b => by rw [I.hvx, I.σ.apply_eq_iff_eq]

theorem tower_semilinear_of_semilinear_of_over {F1 E1 J1 F2 E2 J2 : Type} [Group F1] [Group E1] [Group F2] [Group E2] {C : Cv p F1 E1 J1}
    {C' : Cv p F2 E2 J2} {σ : padicAbsGaloisGroup p} {ψ : C.M ≃+* C'.M} {T : Fx C.π ≃+* Fx C'.π} (h : ProPCurveIsomorphisms.Semi p σ ψ)
    (h' : C.OverT C' ψ T) : C.SemiT C' σ T := fun s => by
  unfold Cv.cs
  rw [h', h]

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
