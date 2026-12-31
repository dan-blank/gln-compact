import AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SplitCase
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.AlternativeStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Statement

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl ActsOnSecondHomologyBy IsInertiaCyclotomicSurfaceExtension IsCyclotomicSurfaceExtension HasNode Circ Over res)
open AbsoluteGrothendieck.ClosedProfiniteNodalTheorem (IsClosedSurfaceGroupExtension₂ IsClosedSurfaceExtensionInertiaOnH2 LeglessNodalConclusion Can)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def W1E (π : E →* Γ) : Prop :=
  ∃ (V : Subgroup π.ker) (ψ : V → ℂ_[p]) (U : Subgroup E), IsOpen (V : Set π.ker) ∧ IsOpen (U : Set E) ∧ ψ ≠ 0 ∧
    isContinuousHomToCp p V ψ ∧ ∀ e ∈ U, ∀ (u : V) (y : π.ker), (y : E) = e * ((u : π.ker) : E) * e⁻¹ →
      ∃ hy : y ∈ V, ψ ⟨y, hy⟩ = chi p (π e) * (π e : padicAbsGaloisGroup p) • ψ u
def H2I (π : E →* Γ) {g : ℕ} (a b : Fin g → (⊤ : Subgroup π.ker)) : Prop :=
  ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ e : E, (π e : padicAbsGaloisGroup p) ∈ U →
    (π e : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → ActsOnSecondHomologyBy p a b (MulAut.conjNormal e) (chE π e)
def HypW (π : E →* Γ) {g : ℕ} (a b : Fin g → (⊤ : Subgroup π.ker)) : Prop :=
  IsOpen (Γ : Set (padicAbsGaloisGroup p)) ∧ Continuous π ∧ Function.Surjective π ∧ ProP p π.ker ∧ SurfSys p ⊤ g a b ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π
end

def InertiaChiOnH2Iff : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), HypW p π a b → (W1E p π ↔ H2I p π a b) ∧ (W1E p π ↔ IsInertiaCyclotomicSurfaceExtension p π a b)
def CircleGivesWeightCondition : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), HypW p π a b → Circ π → W1E p π ∧ IsInertiaCyclotomicSurfaceExtension p π a b
def TreeFromWeightsAndNode : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), HypW p π a b → W1E p π → HasNode π →
    ∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), 0 < k ∧ G.Good p (nl π.ker) g ∧ G.Rig ∧ Nodes π (nl π.ker) G.c ∧
      ∀ e : E, ∃ (u : ℤ_[p]ˣ) (I : CuspidalGraphOfGroups.Iso G G), G.NatBy p G (MulAut.conjNormal e) u I ∧
        ActsOnSecondHomologyBy p a b (MulAut.conjNormal e) u
def CircleGivesChiOnOpenNormal : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), HypW p π a b → Circ π →
    ∃ (Γ0 : Subgroup (padicAbsGaloisGroup p)) (a0 b0 : Fin g → (⊤ : Subgroup (res π Γ0).ker)), Γ0 ≤ Γ ∧
      (Γ0.subgroupOf Γ).Normal ∧ IsCyclotomicSurfaceExtension p (res π Γ0) a0 b0 ∧ HasNode (res π Γ0) ∧
      ∀ i : Fin g, (((a0 i : (res π Γ0).ker) : Over π Γ0) : E) = (a i : π.ker) ∧
        (((b0 i : (res π Γ0).ker) : Over π Γ0) : E) = (b i : π.ker)
def WeightedExtensionsExist : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (g : ℕ), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → 2 ≤ g →
    (∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (a b : Fin g → (⊤ : Subgroup π.ker)),
      HypW p π a b ∧ W1E p π ∧ HasNode π ∧ Circ π) ∧
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (a b : Fin g → (⊤ : Subgroup π.ker)),
      HypW p π a b ∧ HasNode π ∧ ¬ W1E p π ∧ ¬ H2I p π a b

def ProfiniteInertiaChiOnH2Iff : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker),
    IsClosedSurfaceGroupExtension₂ p π α β → CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π → (W1E p π ↔ H2I p π (ProfiniteSurfaceLocalTheorem.tp α) (ProfiniteSurfaceLocalTheorem.tp β))
def CompleteCurveLocalTheoremFromWeights : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ)
    (a b : Fin g → (⊤ : Subgroup π.ker)), IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π →
    ProP p π.ker → SurfSys p ⊤ g a b →
    ((CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π ∧ W1E p π ∧ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (nl π.ker)) ↔ CrossedProductExtension.IsCurveE p π.ker.subtype π (nl π.ker) g)
def EquivalenceWithoutWeights : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 2 ≤ g →
    ((∃ α β : Fin g → π.ker, ProfiniteSurfaceGroupLocal.PreAll α β (nl π.ker) ∧ W1E p π ∧ ProfiniteSurfaceLocalTheorem.Cof p (CompleteCurveLocalTheorem₂.cW0 p) π) ↔
      ProfiniteSurfaceGroupLocal.IsQuotE p π.ker.subtype π (nl π.ker) g True)
def SmoothXorGraphFromWeights : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g : ℕ) (α β : Fin g → π.ker),
    IsClosedSurfaceGroupExtension₂ p π α β → CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π → W1E p π →
    Xor' (ProfiniteSurfaceGroupLocal.IsQuotE p π.ker.subtype π (nl π.ker) g True) (∃ (k : ℕ) (G : CuspidalGraphOfGroups π.ker k 0), LeglessNodalConclusion p π g G)

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights
