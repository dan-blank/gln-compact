import AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.GaugeStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.Statement
namespace AbsoluteGrothendieck.IwasawaAlgebraModules
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries
  MvPowerSeries Matrix Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def om (h n : ℕ) (i : Fin h) : padicIntMvPowerSeries p h := (1 + X i) ^ (p ^ n) - 1
def OmegaIdeal (h n : ℕ) : Ideal (padicIntMvPowerSeries p h) := Ideal.span (Set.range (om p h n))
def th {h : ℕ} (a : Fin h → ℤ_[p]) : padicIntMvPowerSeries p h := ∏ j, onePlusXPadicPow p j (a j)
def mv {h R : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (σ : padicInertiaSubgroup p) (x : Fin R → padicIntMvPowerSeries p h) :
    Fin R → padicIntMvPowerSeries p h :=
  (U σ).mulVec fun r => latticeActionSubst p act σ (x r)
def Mod {h R : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (H0 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) : Prop :=
  IsOpen (H0 : Set (padicInertiaSubgroup p)) ∧ U 1 = 1 ∧
  (∀ σ ∈ H0, ∀ τ ∈ H0, U (σ * τ) = U σ * (U τ).map (latticeActionSubst p act σ)) ∧
  (∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ H0 →
    ∀ i j, U σ i j - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) i j ∈ padicSeriesMaximalIdeal p h ^ k)
def HasHodgeTateJets {h R : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (H0 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)) (n : ℕ)
    (z : Fin h → ℂ_[p]) (k : ℕ) : Prop :=
  ∃ Hz : Subgroup (padicInertiaSubgroup p), IsOpen (Hz : Set (padicInertiaSubgroup p)) ∧ Hz ≤ H0 ∧
    (∀ σ ∈ Hz, isOneModPow p n (inertiaCyclotomicCharVal p σ) ∧
      ∀ i j, (p : ℤ_[p]) ^ n ∣ latticeActionMatrixEntry p act σ i j - if i = j then 1 else 0) ∧
    ∃ (N K : ℕ) (c : Fin N → Fin K → ℂ_[p]) (m : Fin N → Fin K → Fin R → padicIntMvPowerSeries p h)
      (w : Fin N → ℕ),
      (k = 0 → ∀ l, w l ≤ 1) ∧
      (∀ σ ∈ Hz, ∀ l, ∑ q, (σ • c l q) • padicSeriesVecJet p k z
          ((U σ).mulVec fun r => latticeActionSubst p act σ (m l q r)) =
        ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) ^ w l) • ∑ q, c l q • padicSeriesVecJet p k z (m l q)) ∧
      ∀ v : Fin R → (Fin h →₀ ℕ) → ℂ_[p], (∀ r I, k < multiIndexTotalDegree I → v r I = 0) →
        v ∈ Submodule.span ℂ_[p]
          (Set.range fun l => ∑ q, c l q • padicSeriesVecJet p k z (m l q))
def FoxDerivativeData {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F)
    {h : ℕ} (b : Fin h → F) (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h))
    (ab : F → Fin h → ℤ_[p]) (D : F → Fin h → padicIntMvPowerSeries p h)
    (U : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) (padicIntMvPowerSeries p h)) : Prop :=
  (∀ i, Continuous fun g => ab g i) ∧ (∀ g g', ab (g * g') = ab g + ab g') ∧
  (∀ i, ab (b i) = Pi.single i 1) ∧
  (∀ k, IsLocallyConstant fun g => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (th p (ab g))) ∧
  (∀ g g' i, D (g * g') i = D g i + th p (ab g) * D g' i) ∧ (∀ j, D (b j) = Pi.single j 1) ∧
  (∀ k i, IsLocallyConstant fun g => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (D g i)) ∧
  (∀ (σ : H0) g, D (ρ σ g) = mv p act U σ (D g)) ∧ Mod p act H0 U

def Coord (h n j : ℕ) {m : ℕ} (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) : Prop :=
  Function.Surjective π ∧ (∀ f, π f = 0 ↔ ∃ e : ℕ, ((p : ℤ_[p]) ^ e) • f ∈ OmegaIdeal p h n ^ j) ∧
    ∀ k : ℕ, ∃ k' : ℕ, ∀ f ∈ padicSeriesMaximalIdeal p h ^ k', ∀ a, (p : ℤ_[p]) ^ k ∣ π f a
def pc {h R m : ℕ} (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (x : Fin R → padicIntMvPowerSeries p h) :
    Fin R × Fin m → ℤ_[p] := fun q => π (x q.1) q.2
def complexPadicCoordinates {h R m : ℕ} (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (x : Fin R → padicIntMvPowerSeries p h) :
    Fin R × Fin m → ℂ_[p] := fun q => padicIntToComplexPadic p (pc p π x q)
def GG {h m : ℕ} (n R : ℕ) (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (a : ℕ) :
    Submodule ℂ_[p] (Fin R × Fin m → ℂ_[p]) :=
  Submodule.span ℂ_[p] {y | ∃ x : Fin R → padicIntMvPowerSeries p h, (∀ r, x r ∈ OmegaIdeal p h n ^ a) ∧ y = complexPadicCoordinates p π x}
def TT {I : Type} [Fintype I] (Θ : I → I → ℂ_[p]) : Module.End ℂ_[p] (I → ℂ_[p]) :=
  (Matrix.of Θ).mulVecLin
def Two {N : Type} [AddCommGroup N] [Module ℂ_[p] N] (T : Module.End ℂ_[p] N)
    (G : ℕ → Submodule ℂ_[p] N) : Prop :=
  Submodule.span ℂ_[p] {e | T e ∈ G 2 ∨ T e - e ∈ G 2} ⊔ G 1 = ⊤
def BinomialCharacterProperties : Prop := ∀ h : ℕ, (∀ a a' : Fin h → ℤ_[p], th p (a + a') = th p a * th p a') ∧
    th p (0 : Fin h → ℤ_[p]) = 1 ∧ (∀ i : Fin h, th p (Pi.single i 1) = 1 + X i) ∧
    ∀ (n : ℕ) (a : Fin h → ℤ_[p]), (∀ i, (p : ℤ_[p]) ^ n ∣ a i) → th p a - 1 ∈ OmegaIdeal p h n
def PowerSeriesDivisionStep : Prop := ∀ (h N : ℕ) (g : Fin h → padicIntMvPowerSeries p h),
    (∀ i, ∃ u : padicIntMvPowerSeries p h, g i = X i ^ N + (C (p : ℤ_[p]) : padicIntMvPowerSeries p h) * u) → ∀ f : padicIntMvPowerSeries p h,
      ∃ c : (Fin h → Fin N) → ℤ_[p],
        f - ∑ M, c M • ∏ i, (X i : padicIntMvPowerSeries p h) ^ (M i : ℕ) ∈ Ideal.span (Set.range g)
def LatticeCoordinatesExist : Prop := ∀ h n j : ℕ, ∃ (m : ℕ) (π : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] (Fin m → ℤ_[p])), Coord p h n j π
def JetMapSpans : Prop := ∀ (h R n k : ℕ) (z : Fin h → ℂ_[p]), (∀ i, (1 + z i) ^ (p ^ n) = 1) →
    (∀ x y : Fin R → padicIntMvPowerSeries p h, padicSeriesVecJet p k z (x + y) = padicSeriesVecJet p k z x + padicSeriesVecJet p k z y) ∧
    (∀ (c : ℤ_[p]) (x : Fin R → padicIntMvPowerSeries p h), padicSeriesVecJet p k z (c • x) = padicIntToComplexPadic p c • padicSeriesVecJet p k z x) ∧
    (∀ x : Fin R → padicIntMvPowerSeries p h, (∀ r, x r ∈ OmegaIdeal p h n ^ (k + 1)) → padicSeriesVecJet p k z x = 0) ∧
    ∀ v : Fin R → (Fin h →₀ ℕ) → ℂ_[p], (∀ r I, k < multiIndexTotalDegree I → v r I = 0) →
      v ∈ Submodule.span ℂ_[p] (Set.range fun x : Fin R → padicIntMvPowerSeries p h => padicSeriesVecJet p k z x)
def CuspProperties : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x → OnlyWeightsZeroOne p ρ →
    ∀ c, AtCusp p ρ (x c) → ∀ V : Subgroup F, IsOpen (V : Set F) → V.Normal →
    ∃ (H1 : Subgroup (padicInertiaSubgroup p)) (h10 : H1 ≤ H0) (ρ1 : H1 →* MulAut V) (g' m : ℕ) (α' β' : Fin g' → V)
      (y : Fin (m + 1) → V), (∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h10 σ.2⟩ v) ∧
      MarkedGaloisHypotheses p H1 V ρ1 α' β' y ∧ OnlyWeightsZeroOne p ρ1 ∧ AtCusp p ρ1 (y (Fin.last m)) ∧
      ∀ q : F, ∃ (f : H1 → V) (c' : Fin (m + 1)) (v : V), Coc p ρ1 f ∧ TwistActsByCharacterPower p ρ1 f (v * y c' * v⁻¹) ∧
        Near p H1 fun σ => (f σ : F) = q⁻¹ * ρ ⟨σ, h10 σ.2⟩ q
end
end AbsoluteGrothendieck.IwasawaAlgebraModules
