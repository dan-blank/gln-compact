import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.IdealsAndModules
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Statement

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ofTop {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) : OpenInertiaAction p h where
  G := ⊤
  G_open := isOpen_univ
  hom := act.comp (⊤ : Subgroup (padicInertiaSubgroup p)).subtype

def auxiliaryActionDatum {h N : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin N) (Fin N) (padicIntMvPowerSeries p h))
    (σ : padicInertiaSubgroup p) (x : Fin N → padicIntMvPowerSeries p h) : Fin N → padicIntMvPowerSeries p h :=
  (U σ).mulVec fun r => openActionSubst p act σ (x r)

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)}

def Pair (ρ : H0 →* MulAut F) (V : Subgroup F) {h : ℕ} (act : OpenInertiaAction p h) (ab : F → Fin h → ℤ_[p]) :
    Prop :=
  act.G ≤ H0 ∧ actionPreservesSubgroup p ρ act.G V ∧ (∀ i : Fin h, IsHom p V fun y => ab y i) ∧
  (∀ a : Fin h → ℤ_[p], ∃ v ∈ V, ab v = a) ∧
  ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ v ∈ V, ∀ i : Fin h,
    ((ab (ρ σ v) i : ℤ_[p]) : ℚ_[p]) = act (σ : padicInertiaSubgroup p) (fun k => ((ab v k : ℤ_[p]) : ℚ_[p])) i

def Full (ρ : H0 →* MulAut F) (V : Subgroup F) {h : ℕ} (ab : F → Fin h → ℤ_[p]) : Prop :=
  ∀ v : V, ab (v : F) = 0 ↔ ∀ φ ∈ HomsOfWeight₂ p ρ V 1, φ v = 0

def Bas (V W : Subgroup F) {R m : ℕ} (b : Fin R → V) (q : Fin m → F) : Prop :=
  V ≤ W ∧ IsFreeProPBasis p V R b ∧ (∀ k : Fin m, q k ∈ W ∧ q k ∉ V) ∧
  ∀ y ∈ W, y ∉ V → ∃! k : Fin m, y * (q k)⁻¹ ∈ V

def IsFoxDerivationMatrix (ρ : H0 →* MulAut F) (V W : Subgroup F) {h R m : ℕ} (act : OpenInertiaAction p h)
    (ab : F → Fin h → ℤ_[p]) (b : Fin R → V) (q : Fin m → F) (D : F → Fin (R + m) → padicIntMvPowerSeries p h)
    (U : padicInertiaSubgroup p → Matrix (Fin (R + m)) (Fin (R + m)) (padicIntMvPowerSeries p h)) : Prop :=
  (∀ v ∈ V, ∀ y ∈ W, D (v * y) = D v + th p (ab v) • D y) ∧
  (∀ r : Fin R, D (b r : F) = Pi.single (Fin.castAdd m r) 1) ∧
  (∀ k : Fin m, D (q k) = Pi.single (Fin.natAdd R k) 1) ∧
  (∀ (k : ℕ) (i : Fin (R + m)),
    IsLocallyConstant fun y : W => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D (y : F) i)) ∧
  ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ y ∈ W, D (ρ σ y) = auxiliaryActionDatum p act U (σ : padicInertiaSubgroup p) (D y)
end

def OpenGroupStatement : Prop := openGroupSplitting

def LinkStatement : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ →
    ∀ c0 : Fin n, AtCusp p ρ (x c0) → ∀ V W : Subgroup F, IsOpen (V : Set F) →
    ∀ (R m : ℕ) (b : Fin R → V) (q : Fin m → F), Bas p V W b q →
    ∀ (h : ℕ) (act : OpenInertiaAction p h) (ab : F → Fin h → ℤ_[p]), Pair p ρ V act ab → actionPreservesSubgroup p ρ act.G W →
    ∃ (D : F → Fin (R + m) → padicIntMvPowerSeries p h)
      (U : padicInertiaSubgroup p → Matrix (Fin (R + m)) (Fin (R + m)) (padicIntMvPowerSeries p h)),
      IsFoxDerivationMatrix p ρ V W act ab b q D U ∧ galoisOpenActionCocycleData p h (R + m) act act.G U

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup
