import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Defs

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj Legs Cv Cvs FlagAtVertex yAt Edge GraphFieldBijection MkIso CarriesVertexGroupInducing)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA MkAll cu)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups MarkedSurfaceExtensionHypotheses Nod Can WeightAndNoNodeAtSmallLevels)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd MarkedFunctionFieldAction IdentifiesCurve Cmp Over grd IsEdgeExtension)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def CyclotomicCharacterLaws : Prop := (∀ (σ : padicAbsGaloisGroup p) (a : ProfiniteInt₂), IsChi p σ a ↔ a = chA p σ) ∧ chA p 1 = 1 ∧
  (∀ σ τ : padicAbsGaloisGroup p, chA p (σ * τ) = chA p σ * chA p τ) ∧ Continuous (chA p)
def PadicPowers : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (y : F),
    (∀ u : ProfiniteInt₂, ∃! w : F, PwA y u w) ∧ (∀ w : F, w ∈ Cyc y ↔ ∃ u : ProfiniteInt₂, PwA y u w) ∧
    ∀ (u : ProfiniteInt₂) (w : F), PwA y u w ↔ ∀ (N : Subgroup F) (m : ℕ+), N.Normal → IsOpen (N : Set F) → y ^ (m : ℕ) ∈ N →
      w * (y ^ ex u m)⁻¹ ∈ N
def GraphVertexProperties : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker) (k : ℕ) (G : CuspidalGraphOfGroups π.ker k n) (ε : ℕ+ → Qb p),
    MarkedSurfaceExtensionHypotheses p π α β x → Nod p π x g G → IsCompatiblePrimitiveRootSystem₃ ε → IsRigidProfiniteGraph G ∧
      (∀ e : E, ∃ I : CuspidalGraphOfGroups.Iso G G, Legs I ∧ PreservesVertexGroupsAndFlagPowers G G (MulAut.conjNormal e) (chF π e) I) ∧
      (∃ (C : Cvs G) (h : Fin (G.r + 1) → ProfiniteInt₂ˣ), IsCurveStabilizerProfinite C ε h) ∧ (g = 0 → E1 G = ⊤)
def KummerCocycleProperties : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (J : Type) (C : Cv p F E J) (ε : ℕ+ → Qb p)
    (ι : F →* E) (pr : E →* padicAbsGaloisGroup p) (y : J → F) (h : ProfiniteInt₂ˣ) (g : ℕ) (c : J), IsMaximalUnramifiedTower C ε ι pr y h g → IsCompatiblePrimitiveRootSystem₃ ε →
    ι.range = pr.ker → ProfinitePowInjective (y c) → (∀ d : F, Cyc (d * y c * d⁻¹) = Cyc (y c) → d ∈ Cyc (y c)) →
    (∃ s : C.M, C.Par c s) ∧ (∃! O : ValuationSubring (Fx C.π), C.IsPlaceWithCyclicStabiliser ι c (y c) O) ∧
    ∀ O : ValuationSubring (Fx C.π), C.IsPlaceWithCyclicStabiliser ι c (y c) O →
      (∀ e : E, C.KeepsValuationSubring O e ↔ e ∈ Subgroup.normalizer ((Cyc (y c)).map ι : Set E)) ∧
      ∀ s : C.M, C.Par c s → (∃ κ : E → ProfiniteInt₂, IsKummerCocycleAt C ε O s κ) ∧ ∀ κ : E → ProfiniteInt₂, IsKummerCocycleAt C ε O s κ →
        ContinuousOn κ {e : E | C.KeepsValuationSubring O e} ∧
        (∀ e e' : E, C.KeepsValuationSubring O e → C.KeepsValuationSubring O e' → κ (e * e') = κ e + chA p (pr e) * κ e') ∧
        (∀ (a : ProfiniteInt₂) (w : F), PwA (y c) a w → h * κ (ι w) = a) ∧
        ∀ (s' : C.M) (κ' : E → ProfiniteInt₂) (ρ : ℕ+ → Qb p), C.Par c s' → IsKummerCocycleAt C ε O s' κ' →
          (C.b c).1.valuation (s' / s - algebraMap (Qb p) C.M (ρ 1)) < 1 → (∀ m m' : ℕ+, ρ (m * m') ^ (m' : ℕ) = ρ m) →
          ∃ a : ProfiniteInt₂, ∀ e : E, C.KeepsValuationSubring O e → ∀ m : ℕ+, pr e (ρ m) =
            ε m ^ ex (κ' e - κ e - (chA p (pr e) - 1) * a) m * ρ m
def ExistsCompleteCurveInstance : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (k n : ℕ) (S : NodalGraphShape k n) (h : Fin (S.r + 1) → ProfiniteInt₂ˣ)
    (θ : Fin k → Γ → ProfiniteInt₂), (∀ v : Fin (S.r + 1), S.gv v = 0) → (∀ e : Fin k, IsCyclotomicCocycleProfinite (θ e)) →
    ∃ δ : Dat p Γ S, δ.IsProfiniteNodalDatum ∧ δ.h = h ∧ δ.θ = θ
end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
