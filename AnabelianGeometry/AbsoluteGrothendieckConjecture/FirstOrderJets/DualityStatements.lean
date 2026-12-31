import AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.JetStatements

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

instance instCpCapGroup {B : ClosedSurfaceGroupGalois.L0.Base p} (c : ClosedSurfaceGroupGalois.L0.Cap p B) : ClosedNormalSubgroupData c.F :=
  ⟨ClosedSurfaceGroupGalois.Up.L0.Rad c.x, Subgroup.is_normal_topologicalClosure _, Subgroup.isClosed_topologicalClosure _⟩

section
variable {G K : Type} [Group G] [Field K]
def lt (y : G) (m : G → K) : G → K := fun w => m (y * w)
def Crs (W : Submodule K (G → K)) (Φ : W →ₗ[K] (G → K)) : Prop :=
  ∀ (m m' : W) (y z : G), (m' : G → K) = lt y m → Φ m (y * z) - Φ m y = Φ m' z
def adT (T : Module.End K (G → K)) (W : Submodule K (G → K)) (hT : ∀ m ∈ W, T m ∈ W) :
    Module.End K (W →ₗ[K] (G → K)) :=
  LinearMap.llcomp K W (G → K) (G → K) T - LinearMap.lcomp K (G → K) (T.restrict hT)
def cv (c : G →₀ K) (m : G → K) : G → K := fun w => c.sum fun y a => a * m (y * w)
end

section
variable {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F]
structure IsStableFunctionSpace (T : Module.End ℂ_[p] (F → ℂ_[p])) (W : Submodule ℂ_[p] (F → ℂ_[p])) : Prop where
  fin : FiniteDimensional ℂ_[p] W
  pol : ∃ (V : Subgroup F) (j : ℕ), V.Normal ∧ IsOpen (V : Set F) ∧ ∀ m ∈ W, m ∈ Pol p V j
  factorsThroughCuspQuotientOfMem : ∀ m ∈ W, FactorsThroughCuspQuotient m
  one : (1 : F → ℂ_[p]) ∈ W
  lft : ∀ m ∈ W, ∀ y : F, lt y m ∈ W
  rgt : ∀ m ∈ W, ∀ y : F, (fun w : F => m (w * y)) ∈ W
  inv : ∀ m ∈ W, (fun w : F => m w⁻¹) ∈ W
  st : ∀ m ∈ W, T m ∈ W
def WDr (T : Module.End ℂ_[p] (F → ℂ_[p])) (W : Submodule ℂ_[p] (F → ℂ_[p])) : Prop :=
  (∀ m ∈ W, PP T 2 m = 0) ∧ ∃ (h : ℕ) (w : Fin h → ℕ) (c : Fin h → F →₀ ℂ_[p]),
    (∀ i : Fin h, cv (c i) (1 : F → ℂ_[p]) = 0) ∧
    (∀ i : Fin h, ∀ m ∈ W, cv (c i) (T m) = T (cv (c i) m) + (w i : ℂ_[p]) • cv (c i) m) ∧
    (∀ i : Fin h, w i = 1 → ∀ m ∈ W, ∃ (l : Fin h) (m' : F → ℂ_[p]), w l = 0 ∧ m' ∈ W ∧ cv (c i) m = cv (c l) m') ∧
    ∀ m ∈ W, (∀ i : Fin h, w i = 1 → cv (c i) m = 0) → T m = 0
omit [ClosedNormalSubgroupData F] in
def DifferencesInSpace (W : Submodule ℂ_[p] (F → ℂ_[p])) : Set (F → ℂ_[p]) :=
  {f | Continuous f ∧ f 1 = 0 ∧ ∀ y : F, (fun w : F => f (w * y) - f w) ∈ W}
omit [ClosedNormalSubgroupData F] in
def CrossedHomsToDual (W : Submodule ℂ_[p] (F → ℂ_[p])) : Set (W →ₗ[ℂ_[p]] (F → ℂ_[p])) :=
  {Φ | (∀ m : W, Continuous (Φ m)) ∧ Crs W Φ}
variable {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)
def WW (V : Subgroup F) (D : Set (ℕ × ℕ)) : Set (F → ℂ_[p]) :=
  {m | ∀ q : F, (fun v : V => m (v * q)) ∈ BidegreeSpan p ρ V D}
end

def PrescribedDifferencesExist : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (R : ℕ) (b : Fin R → (⊤ : Subgroup F)), ProP p F →
    IsFreeProPBasis p ⊤ R b → ∀ m : Fin R → F → ℂ_[p], (∀ r : Fin R, Continuous (m r)) →
    ∃ h : F → ℂ_[p], Continuous h ∧ h 1 = 0 ∧ ∀ (r : Fin R) (w : F), h (w * b r) - h w = m r w
def JetSpacesBasicFacts : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F), Ctx p ρ →
    ∀ T : Module.End ℂ_[p] (F → ℂ_[p]), IsSen p (ac p ρ) T → ∀ (W : Submodule ℂ_[p] (F → ℂ_[p])) (hW : IsStableFunctionSpace p T W),
    (∃ S : Submodule ℂ_[p] (F → ℂ_[p]), FiniteDimensional ℂ_[p] S ∧ (S : Set (F → ℂ_[p])) = DifferencesInSpace p W) ∧
    (∀ f ∈ DifferencesInSpace p W, f ∈ Fn p (ac p ρ) ∧ T f ∈ DifferencesInSpace p W ∧
      ((∀ σ : H0, ∀ r ∈ (ClosedNormalSubgroupData.N : Subgroup F), ρ σ r ∈ (ClosedNormalSubgroupData.N : Subgroup F)) → FactorsThroughCuspQuotient f → FactorsThroughCuspQuotient (T f))) ∧
    (∀ Φ ∈ CrossedHomsToDual p W, (∀ m : W, Φ m ∈ DifferencesInSpace p W) ∧ adT T W hW.st Φ ∈ CrossedHomsToDual p W) ∧
    ∀ f ∈ DifferencesInSpace p W, f ∈ Submodule.span ℂ_[p] {f' : F → ℂ_[p] | ∃ Φ ∈ CrossedHomsToDual p W, ∃ m : W, f' = Φ m}
def CuspProperties : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B), c.n = 1 → (∀ i, AtCusp p c.ρ (c.x i)) →
    ∀ T : Module.End ℂ_[p] (c.F → ℂ_[p]), IsSen p (ac p c.ρ) T → Ctx p c.ρ →
    ∀ W : Submodule ℂ_[p] (c.F → ℂ_[p]), IsStableFunctionSpace p T W → ∀ f ∈ DifferencesInSpace p W, ∀ i : Fin c.n,
      ((fun w : c.F => T f (w * c.x i) - T f w) =
        T (fun w : c.F => f (w * c.x i) - f w) + fun w : c.F => f (w * c.x i) - f w) ∧
      ((∀ w : c.F, f (w * c.x i) = f w) → FactorsThroughCuspQuotient f)
def CappedGroupContext : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B), Ctx p c.ρ
section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [ClosedNormalSubgroupData F] (ρ : H0 →* MulAut F)
def DepthThreeHypothesesOverSubgroup [IsTopologicalGroup F] : Prop := ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → (ClosedNormalSubgroupData.N : Subgroup F) ≤ V →
  ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h10 : H1 ≤ H0) (ρ1 : H1 →* MulAut V) (g m : ℕ) (α β : Fin g → V)
    (y : Fin (m + 1) → V) (e : Multiplicative ℤ_[p] →* V),
    (∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v) ∧ MarkedGroupHypotheses p H1 V ρ1 α β y e ∧
    (∀ i : Fin (m + 1), (y i : F) ∈ (ClosedNormalSubgroupData.N : Subgroup F)) ∧
    (∀ φ : V → ℂ_[p], Continuous φ → (∀ u v : V, φ (u * v) = φ u + φ v) → (∀ i : Fin (m + 1), φ (y i) = 0) → KillsInterCuspSubgroup V φ) ∧
    ∀ q : F, ∃ (f : H1 → V) (i : Fin (m + 1)) (v : V), Coc p ρ1 f ∧ TwistActsByCharacterPower p ρ1 f (v * y i * v⁻¹) ∧
      Near p H1 fun σ : H1 => (f σ : F) = q⁻¹ * ρ ⟨σ, h10 σ.2⟩ q
end
end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves
