import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Statements.Invariants

namespace AbsoluteGrothendieck.MultivariableSenOperator.Stmt

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def TateBoundEveryLattice : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (S : W4Base p ℂ_[p] (padicInertiaSubgroup p)),
    (∀ σ, S.chi σ = inertiaCyclotomicChar p σ) → (∀ a : ℤ_[p], S.ι a = (rankOneBaseCp p).ι a) → openSubgroupLatticeActionStatement S

def isHodgeTateLatticeAction (e : ℕ) (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e)))
    (c0 : padicRationalSpace p (1 + e) →+ ℂ_[p]) (up : Fin e → (padicRationalSpace p (1 + e) →+ ℂ_[p])) : Prop :=
  (∀ (σ : padicInertiaSubgroup p) (a : padicRationalSpace p (1 + e)), (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖act σ a i‖ ≤ 1) ∧
  (∀ a, Continuous fun σ : padicInertiaSubgroup p => act σ a) ∧
  Continuous c0 ∧ (∀ l, Continuous (up l)) ∧
  (∀ a, c0 a = 0 → a = 0) ∧
  (∀ σ a, c0 (act σ a) = (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ) * σ • c0 a) ∧
  (∀ σ l a, up l (act σ a) = σ • up l a) ∧
  ∀ (lc : ℂ_[p]) (lu : Fin e → ℂ_[p]), (∀ a, lc * c0 a + ∑ l, lu l * up l a = 0) →
    lc = 0 ∧ lu = 0

abbrev padicIntMvPowerSeries (h : ℕ) : Type := MvPowerSeries (Fin h) ℤ_[p]

def onePlusXPadicPow {h : ℕ} (i : Fin h) (a : ℤ_[p]) : padicIntMvPowerSeries p h :=
  MvPowerSeries.subst (fun _ : Fin 1 => (X i : padicIntMvPowerSeries p h)) (padicBinomialSeries₂ (RingHom.id ℤ_[p]) a)

def latticeActionMatrixEntry {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (σ : padicInertiaSubgroup p)
    (i j : Fin h) : ℤ_[p] :=
  if hx : ‖act σ (Pi.single i 1) j‖ ≤ 1 then ⟨act σ (Pi.single i 1) j, hx⟩ else 0

def latticeActionSubst {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) (σ : padicInertiaSubgroup p)
    (f : padicIntMvPowerSeries p h) : padicIntMvPowerSeries p h :=
  MvPowerSeries.subst (fun i : Fin h => (∏ j, onePlusXPadicPow p j (latticeActionMatrixEntry p act σ i j)) - 1) f

def padicSeriesMaximalIdeal (h : ℕ) : Ideal (padicIntMvPowerSeries p h) :=
  Ideal.span (insert (C (p : ℤ_[p])) (Set.range fun i : Fin h => (X i : padicIntMvPowerSeries p h)))

def padicSeriesTaylorCoeff {h : ℕ} (z : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) (I : Fin h →₀ ℕ) : ℂ_[p] :=
  ∑' J : Fin h →₀ ℕ, (rankOneBaseCp p).ι (coeff J f) *
    ∏ i, (((J i).choose (I i) : ℕ) : ℂ_[p]) * z i ^ (J i - I i)

def padicSeriesVecJet {h R : ℕ} (k : ℕ) (z : Fin h → ℂ_[p]) (m : Fin R → padicIntMvPowerSeries p h) :
    Fin R → (Fin h →₀ ℕ) → ℂ_[p] :=
  fun r I => if multiIndexTotalDegree I ≤ k then padicSeriesTaylorCoeff p z (m r) I else 0

end

end AbsoluteGrothendieck.MultivariableSenOperator.Stmt
