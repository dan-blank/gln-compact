import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.SenOperatorTilt.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.HodgeTateGammaModules

namespace AbsoluteGrothendieck.SenDataFromTilt.Stmt

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt MvPowerSeries Filter
  Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev inertiaCyclotomicCharVal (σ : padicInertiaSubgroup p) : ℤ_[p] := ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p])

def senCocycleMatrixCp {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (σ : padicInertiaSubgroup p) :
    Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS :=
  cocycleBaseChangeCp p (fun _ => U σ) 0

def torsionPointRadius (n : ℕ) : ℝ := (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) ^ (n + 1) * ((p : ℝ) - 1)))

def senSemilinearAction (hp3 : 3 ≤ p) {R : ℕ} (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p))
    (σ : padicInertiaSubgroup p) (v : Fin R → (rankOneBaseCp p).PS) : Fin R → (rankOneBaseCp p).PS :=
  (senCocycleMatrixCp p U σ).mulVec fun i => (multFormalGroupFunctions p hp3).act σ (v i)

def hasSenDerivative₂ (hp3 : 3 ≤ p) (r : ℝ) (H : Subgroup (padicInertiaSubgroup p)) {R : ℕ}
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (v w : Fin R → (rankOneBaseCp p).PS) : Prop :=
  (∀ i, v i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) ∧ (∀ i, w i ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g r) ∧
  ∃ Hv : Subgroup (padicInertiaSubgroup p), IsOpen (Hv : Set (padicInertiaSubgroup p)) ∧ Hv ≤ H ∧
    (∀ σ ∈ Hv, inertiaCyclotomicCharVal p σ = 1 → senSemilinearAction p hp3 U σ v = v) ∧
    Tendsto (fun σ => vectorGaussNorm r (fun i =>
        MvPowerSeries.C ((rankOneBaseCp p).ι (inertiaCyclotomicCharVal p σ - 1))⁻¹ * (senSemilinearAction p hp3 U σ v i - v i) - w i))
      (𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicCharVal p σ ≠ 1}] 1) (𝓝 0)

def CharPNormalCosetFamily : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (_ : 3 ≤ p) (Cb : Type) [NontriviallyNormedField Cb]
    [IsUltrametricDist Cb] [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p]
    [MulSemiringAction (baseGaloisGroup p) Cb] (_TD : CyclotomicTiltData p Cb)
    (I : Type) [Nonempty I] (H : Subgroup (baseGaloisGroup p)) (Ub : baseGaloisGroup p → I → I → Cb),
    IsOpen (H : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H Ub →
    ∃ (H' : Subgroup (baseGaloisGroup p)) (γ : baseGaloisGroup p) (m c' : ℕ) (B B' : I → I → Cb),
      IsOpen (H' : Set (baseGaloisGroup p)) ∧ H' ≤ H ∧ γ ∈ H' ∧ 1 ≤ m ∧
      ‖((inertiaCyclotomicChar p γ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ = (p : ℝ) ^ (-(m : ℤ)) ∧
      (∀ σ ∈ H', ‖((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ))) ∧
      isNullColMatrix B ∧ isNullColMatrix B' ∧ tsumMatrixMul B B' = infiniteIdentityMatrix ∧ tsumMatrixMul B' B = infiniteIdentityMatrix ∧
      matrixSupNorm (B - infiniteIdentityMatrix) < 1 ∧ matrixSupNorm (B' - infiniteIdentityMatrix) < 1 ∧
      (∀ σ ∈ H', inertiaCyclotomicChar p σ = 1 → tsumMatrixMul (Ub σ) (fun i j => σ • B i j) = B) ∧
      (∀ k : ℕ, matrixSupNorm (tsumMatrixMul B' (tsumMatrixMul (Ub (γ ^ (p ^ (k + c'))))
        (fun i j => γ ^ (p ^ (k + c')) • B i j)) - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-((p : ℝ) ^ k))) ∧
      (∀ g ∈ cyclotomicCharKer p, ∀ h ∈ H' ⊓ cyclotomicCharKer p, g * h * g⁻¹ ∈ H') ∧
      ∃ (d : ℕ) (Q : Finset (baseGaloisGroup p)) (e' : Fin d → Cb) (ep : ℝ),
        (∀ q ∈ Q, q ∈ cyclotomicCharKer p) ∧ (∀ g ∈ cyclotomicCharKer p, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H') ∧
        Q.card = d ∧ (∀ i, ‖e' i‖ ≤ 1 ∧ isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (e' i)) ∧
        0 ≤ ep ∧ ep < 1 / 8 ∧
        (p : ℝ) ^ (-ep) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (e' i * e' j)).det‖ ∧
        ∀ (k : ℕ) (i : Fin d), ‖γ ^ (p ^ (k + c')) • e' i - e' i‖ ≤ (p : ℝ) ^ (-((p : ℝ) ^ k))

end

end AbsoluteGrothendieck.SenDataFromTilt.Stmt
