import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Statement
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def GenusZeroStatement : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    g = 0 → OnlyWeightsZeroOne p ρ

def CuspsOf {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n n' : ℕ}
    (x : Fin n → F) (V : Subgroup F) (y : Fin n' → V) : Prop :=
  (∀ e, ∃ c, IsLift V (x c) (y e)) ∧
    ∀ c (t : F), ∃ e, ∃ v ∈ V, Cyc (t * x c * t⁻¹) ⊓ V = Cyc (v * y e * v⁻¹)

def OpenSubgroupTypeWithCusps : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), ProP p F → MarkSys p α β x →
    ∀ V : Subgroup F, IsOpen (V : Set F) → ∀ c1 : Fin n,
      ∃ (g' m : ℕ) (α' β' : Fin g' → V) (y : Fin (m + 1) → V), MarkSys p α' β' y ∧ CuspsOf x V y ∧
        Cyc (y (Fin.last m) : F) = Cyc (x c1) ⊓ V

def HCb {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ} (x : Fin n → F)
    (N : Subgroup F) : Submodule ℂ_[p] (ContinuousPadicComplexHoms p N) where
  carrier := {φ | ∀ d : N, (d : F) ∈ Cusp x → (φ : N → ℂ_[p]) d = 0}
  add_mem' := by intro f g hf hg d hd; simp [hf d hd, hg d hd]
  zero_mem' := by intro d _; simp
  smul_mem' := by intro c f hf d hd; simp [hf d hd]

def cappedWeightMultiplicity {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {n : ℕ} (x : Fin n → F)
    (N : Subgroup F) (Th : Module.End ℂ_[p] (ContinuousPadicComplexHoms p N)) (k : ℤ) : ℕ :=
  Module.finrank ℂ_[p] (Module.End.eigenspace Th (k : ℂ_[p]) ⊓ HCb p x N : Submodule ℂ_[p] (ContinuousPadicComplexHoms p N))

def TwistN (H0 : Subgroup (padicInertiaSubgroup p)) (V : Type) [Group V] [TopologicalSpace V]
    (ρ : H0 →* MulAut V) {n : ℕ} (x : Fin n → V) (R : ℕ) : Prop :=
  ∀ ψ : (⊤ : Subgroup V) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ → ψ ≠ 1 →
    (∀ c, ψ ⟨x c, Subgroup.mem_top _⟩ = 1) →
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧
      PreservesSubgroupChar p ρ H ⊤ ψ ∧
      ∃ φ : Fin R → ((⊤ : Subgroup V) → ℂ_[p]), (∀ j, φ j ∈ crossedHomSubmodule p ⊤ ψ) ∧
        (∀ c : Fin R → ℂ_[p], (∑ j, c j • φ j) ∈ coboundarySubmodule p ⊤ ψ → c = 0) ∧
        ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ j, twistedEquivarianceDefect p ρ ⊤ σ 1 (φ j) ∈ coboundarySubmodule p ⊤ ψ

def LinkStatement : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    GaloisEigenclassElements p ρ ⊆ Cusp x → OnlyWeightsZeroOne p ρ → AbsoluteGrothendieck.SenOperatorDepthTwo.homSpannedByWeightsZeroOne p H0 F ρ ∧ TwistN p H0 F ρ x (g + n - 1)

def RestrictionStatement : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    ∀ (V : Subgroup F) (g' n' : ℕ) (α' β' : Fin g' → V) (y : Fin n' → V), IsOpen (V : Set F) →
      MarkSys p α' β' y → CuspsOf x V y →
      ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (ρ1 : H1 →* MulAut V),
        (∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h σ.2⟩ v) ∧ MarkedGaloisHypotheses p H1 V ρ1 α' β' y ∧
        (GaloisEigenclassElements p ρ ⊆ Cusp x → GaloisEigenclassElements p ρ1 ⊆ Cusp y) ∧ (OnlyWeightsZeroOne p ρ → OnlyWeightsZeroOne p ρ1)
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
