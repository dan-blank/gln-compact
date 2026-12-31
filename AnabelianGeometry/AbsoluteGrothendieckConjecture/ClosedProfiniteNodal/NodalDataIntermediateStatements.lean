import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsQuotE cu)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups Perm prV yG)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd MarkedFunctionFieldAction IdentifiesCurve Cmp Over grd IsEdgeExtension)
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (ProfiniteInt₂ PwA ProfinitePowInjective PreservesVertexGroupsAndFlagPowers IsRigidProfiniteGraph chA chF IsCurveStabilizerProfinite IsThicknessClass DIs Cusp_Cut Cov_Cut Lim_Cut H0_Cut)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section

def IsStableConnectedShape {k n : ℕ} (S : NodalGraphShape k n) : Prop := 0 < k ∧ (∀ v : Fin (S.r + 1), 3 ≤ 2 * S.gv v + S.nv v) ∧
  ∀ A : Set (Fin (S.r + 1)), 0 ∈ A → (∀ e : Fin k, S.vo e ∈ A ↔ S.vt e ∈ A) → ∀ v : Fin (S.r + 1), v ∈ A
def Con_Cut : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (k n : ℕ) (S : NodalGraphShape k n) (A : Grd F S) (x : Fin n → F),
    n = 0 → 0 < k → HasHyperbolicVertexGroups A.gr x → PresAll A.gr → IsStableConnectedShape S ∧ ∀ v : Fin (S.r + 1), 1 ≤ S.nv v

variable (p : ℕ) [Fact p.Prime]
section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def IsClosedSurfaceGroupExtension (π : E →* Γ) {g n : ℕ} (α β : Fin g → π.ker) (x : Fin n → π.ker) : Prop :=
  IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ n = 0 ∧ 3 ≤ 2 * g + n ∧ PreAll α β x
def Nod (π : E →* Γ) {k n : ℕ} (x : Fin n → π.ker) (g : ℕ) (G : CuspidalGraphOfGroups π.ker k n) : Prop :=
  HasHyperbolicVertexGroups G x ∧ G.Conn p ∧ (G.Cnt g ∧ 0 < k) ∧ PresAll G ∧ NoInclusionsBetweenVertexGroups G.D ∧ Perm π G.vx G.D (fun b : GraphFlag k n => Cyc (G.y b)) ∧
  IsOpen (E1 G : Set E) ∧ (E1 G).Normal ∧
  (∀ v : Fin (G.r + 1), (VertexStabiliser₂ G v).map π = (E1 G).map π ∧ VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
  ∀ v : Fin (G.r + 1), IsQuotE p (inc G v) (prV G v) (yG G v) (G.gv v) True
end

def Cpl_Cut : Prop := Con_Cut → p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (N : Subgroup F) (F1 : Type) [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1]
    [TotallyDisconnectedSpace F1]
    (q : N →* F1) (k n : ℕ) (S : NodalGraphShape k n) (A : Grd N S) (x : Fin n → N), IsOpen (N : Set F) → ProfiniteSurfaceGroupLocal.Up p N q → n = 0 → 0 < k →
    HasHyperbolicVertexGroups A.gr x → PresAll A.gr →
    ∃ (g1 : ℕ) (α1 β1 : Fin g1 → F1) (x1 : Fin n → F1) (A1 : Grd F1 S) (d : GraphFlag k n → N), ProP p F1 ∧
      ClosedGroupLevels.IsClosedProPSurfacePresentation p α1 β1 x1 ∧ A1.gr.Good p x1 g1 ∧ A1.gr.Rig ∧
      (∀ w : Fin (S.r + 1), A1.D w = (A.D w).map q ∧ (∀ j : Fin (S.nv w), (A1.z w j : F1) = A1.y (S.ev w j).1) ∧
        ∀ u ∈ A.D w, q u = 1 ↔ CurveGroupIsomorphisms.InO p (A.D w) u) ∧
      (∀ b : GraphFlag k n, d b ∈ A.D (S.vx b) ∧ A1.y b = q (d b * A.y b * (d b)⁻¹)) ∧
      ∀ e : Fin k, A1.t e = q (d (Sum.inl (e, true)) * A.t e * (d (Sum.inl (e, false)))⁻¹)
def Rig_Cut : Prop := Cusp_Cut p → Con_Cut → Cov_Cut → Cpl_Cut p → p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F]
    (k n : ℕ) (G : CuspidalGraphOfGroups F k n) (x : Fin n → F), n = 0 → 0 < k → HasHyperbolicVertexGroups G x → PresAll G →
    IsRigidProfiniteGraph G ∧ G.Conn p ∧ ∀ v : Fin (G.r + 1), 1 ≤ G.nv v
def Stab_Cut : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n),
    IsClosedSurfaceGroupExtension p π α β x → Nod p π x g G → IsRigidProfiniteGraph G ∧ (∀ v : Fin (G.r + 1), 1 ≤ G.nv v) ∧
    (∀ e : E, ∃ (u : ProfiniteInt₂ˣ) (I : CuspidalGraphOfGroups.Iso G G), Legs I ∧ PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) u I ∧ (e ∈ E1 G → (u : ProfiniteInt₂) = chF π e) ∧
      (e ∈ E1 G ↔ I.τ = Equiv.refl _)) ∧
    IsOpen (E1 G : Set E) ∧ (E1 G).Normal ∧ π.ker ≤ E1 G ∧
    (∀ v : Fin (G.r + 1), IsClosed (VertexStabiliser₂ G v : Set E) ∧ (VertexStabiliser₂ G v).map π = (E1 G).map π ∧
      VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype) ∧
    (∀ b : GraphFlag k n, IsClosed (St G b : Set E) ∧ St G b ≤ VertexStabiliser₂ G (G.vx b) ∧ (St G b).map π = (E1 G).map π ∧
      St G b ⊓ π.ker = (Cyc (G.y b)).map π.ker.subtype ∧ ProfinitePowInjective (G.y b) ∧
      (∀ γ ∈ St G b, PwA (G.y b) (chF π γ) (MulAut.conjNormal γ (G.y b))) ∧
      ∀ γ ∈ VertexStabiliser₂ G (G.vx b), ∃ d ∈ G.D (G.vx b), ((d : π.ker) : E)⁻¹ * γ ∈ St G b) ∧
    ∀ (b1 b2 : GraphFlag k n) (t : π.ker), Edge G b1 b2 t → t * G.y b2 * t⁻¹ * G.y b1 = 1 ∧
      ∀ γ : E, γ ∈ St G b1 ↔ (t : E)⁻¹ * γ * t ∈ St G b2
def Crv_Cut : Prop := Stab_Cut p → p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (ε : ℕ+ → Qb p),
    IsClosedSurfaceGroupExtension p π α β x → Nod p π x g G → IsCompatiblePrimitiveRootSystem₃ ε →
    ∃ (C : Cvs G) (h : Fin (G.r + 1) → ProfiniteInt₂ˣ), IsCurveStabilizerProfinite C ε h
end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
