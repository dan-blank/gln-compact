import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement02
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CrossedMapStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.GaugeStatement
namespace AbsoluteGrothendieck.ClosedSurfaceGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
open AbsoluteGrothendieck.InertiaProjectiveLifting (ActsOnFormByCyclotomicChar)
open AbsoluteGrothendieck.TruncatedMagnusSeries (Coc Der KK Tr)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
def ClosedSurfaceGroupHypotheses (ρ : H0 →* MulAut F) {g : ℕ} (a b : Fin g → (⊤ : Subgroup F)) : Prop :=
  GalHypS p H0 F ρ ∧ SurfSys p ⊤ g a b ∧ ActsOnFormByCyclotomicChar p ρ a b
def DualTo {g : ℕ} (a b : Fin g → (⊤ : Subgroup F)) (c : F) (l : F → ℤ_[p]) : Prop :=
  IsHom p ⊤ l ∧ ∀ l', IsHom p ⊤ l' → om p a b l l' = l' c
def TwistKeepsCuspClasses (ρ : H0 →* MulAut F) (D : Subgroup F) {n : ℕ} (y : Fin n → D) : Prop :=
  ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F) (ρ1 : H1 →* MulAut D),
    IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ TwistOn p ρ D H1 h f ρ1 ∧ isJointlyContinuousAction p H1 D ρ1 ∧ ∀ e, OpenKeepsCyclicClass p ρ1 (y e)
end

def ElementHasWeightClosed : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), ClosedSurfaceGroupHypotheses p ρ a b →
    (∀ d ∈ GaloisEigenclassElements p ρ, d ≠ 1 → ∀ c, d ∈ Cyc c → ∃ w, WtC p ρ c w) ∧
      ∀ (τ : H0) c w, WtC p ρ c w → WtC p ρ (ρ τ c) w
def WeightsOrthogonalOfSumNeOne₂ : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), ClosedSurfaceGroupHypotheses p ρ a b →
    ∀ c c' w w', WtC p ρ c w → WtC p ρ c' w' → w + w' ≠ 1 → OrthAll p c c'
def FinitelyManyStableClasses : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), ClosedSurfaceGroupHypotheses p ρ a b →
    ∃ (k : ℕ) (c : Fin k → F), (∀ i, MaxCyc (c i) ∧ OpenKeepsCyclicClass p ρ (c i)) ∧ GaloisEigenclassElements p ρ ⊆ Cusp c ∪ {1}
def StableClassMemClosed : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), ClosedSurfaceGroupHypotheses p ρ a b →
    ∀ c : F, MaxCyc c → OpenKeepsCyclicClass p ρ c → c ∈ GaloisEigenclassElements p ρ
def CyclotomicActionWeightOne : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), ClosedSurfaceGroupHypotheses p ρ a b →
    ∀ c : F, MaxCyc c → OpenActsByCyclotomicOnClass p ρ c → WtC p ρ c 1
def HypothesesPassToOpen : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), ClosedSurfaceGroupHypotheses p ρ a b →
    ∀ V : Subgroup F, IsOpen (V : Set F) →
      ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (ρ1 : H1 →* MulAut V) (g' : ℕ)
        (a' b' : Fin g' → (⊤ : Subgroup V)), (∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h σ.2⟩ v) ∧
        ClosedSurfaceGroupHypotheses p ρ1 a' b' ∧ (OnlyWeightsZeroOne p ρ → OnlyWeightsZeroOne p ρ1) ∧
        ∀ c : F, MaxCyc c → ∃ y : V, Cyc (y : F) = Cyc c ⊓ V ∧ MaxCyc y ∧
          (OpenKeepsCyclicClass p ρ c → OpenKeepsCyclicClass p ρ1 y) ∧ (OpenActsByCyclotomicOnClass p ρ1 y → OpenActsByCyclotomicOnClass p ρ c) ∧ (AtCusp p ρ c → AtCusp p ρ1 y)
def EdgeDualKillsStabilisers : Prop := CrossingHomNeZero p → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), ProP p F → SurfSys p ⊤ g a b → isProfiniteTreeModP p c V o t →
    (∀ s, MaxCyc (c s)) → NoPartIsCoboundary p c o t → ∀ s, (∃ l ∈ locallyConstantHomsZMod p F, l (c s) ≠ 0) →
    ∀ l, DualTo p a b (c s) l → ∀ v : V, ∀ d ∈ stabilizer F v, l d = 0
def StableClassGraphOfGroups : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), ClosedSurfaceGroupHypotheses p ρ a b →
    ∀ (k : ℕ) (z : Fin k → F), 0 < k → orthogonalProcyclicHypotheses p g a b z → (∀ s, OpenKeepsCyclicClass p ρ (z s)) →
    ∃ (r : ℕ) (D : Fin r → Subgroup F) (o t : Fin k → Fin r) (u u' : Fin k → F)
      (gv nv : Fin r → ℕ) (α' β' : ∀ v, Fin (gv v) → D v) (y : ∀ v, Fin (nv v) → D v),
      GraphOf p (Fin.elim0 : Fin 0 → F) z D o t u u' gv nv α' β' y ∧ Paired z D o t u u' nv y ∧
      (∀ v, OpenKeepsSubgroupUpToConj p ρ (D v) ∧ Per (D v) (y v) (Cusp z)) ∧
      ∀ s, (∃ l ∈ locallyConstantHomsZMod p F, l (z s) ≠ 0) → ∀ l, DualTo p a b (z s) l → ∀ v, ∀ d ∈ D v, l d = 0
def SectionKeepingCuspClasses : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), ClosedSurfaceGroupHypotheses p ρ a b →
    ∀ (k : ℕ) (z : Fin k → F) (D : Subgroup F) (g' n' : ℕ) (α' β' : Fin g' → D) (y : Fin n' → D),
      IsClosed (D : Set F) → MarkSys p α' β' y → (∀ s, MaxCyc (z s) ∧ OpenKeepsCyclicClass p ρ (z s)) →
      (∀ e, ∃ s u, Cyc (y e : F) = Cyc (u * z s * u⁻¹)) → OpenKeepsSubgroupUpToConj p ρ D → Per D y (Cusp z) → TwistKeepsCuspClasses p ρ D y
def PrimitiveStableClassCyclotomic : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), ClosedSurfaceGroupHypotheses p ρ a b →
    ∀ c : F, MaxCyc c → OpenKeepsCyclicClass p ρ c → (∃ l ∈ locallyConstantHomsZMod p F, l c ≠ 0) → OpenActsByCyclotomicOnClass p ρ c
def StableClassCyclotomic : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), ClosedSurfaceGroupHypotheses p ρ a b →
    ∀ c : F, MaxCyc c → OpenKeepsCyclicClass p ρ c → OpenActsByCyclotomicOnClass p ρ c
def HomExtendsToOpenSubgroup : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F], ProP p F → Surf p (⊤ : Subgroup F) → ∀ G U0 : Subgroup F,
    IsClosed (G : Set F) → IsOpen (U0 : Set F) → G ≤ U0 → FiniteDimensional (ZMod p) (locallyConstantHomsZMod p G) →
    ∃ U : Subgroup F, IsOpen (U : Set F) ∧ G ≤ U ∧ U ≤ U0 ∧
      ∀ l, IsHom p G l → ∃ L, IsHom p U L ∧ ∀ x ∈ G, L x = l x
end
end AbsoluteGrothendieck.ClosedSurfaceGroups
