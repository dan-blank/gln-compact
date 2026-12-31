import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.StepStatements

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Tilt

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def sharpRoot (TD : CyclotomicTiltData p Cb) (N : ℕ) (x : Cb) : ℂ_[p] :=
  TD.sharp ((iterateFrobeniusEquiv Cb p N).symm x)

def normSharpRootEq (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (N : ℕ) (x : Cb), ‖sharpRoot p TD N x‖ = ‖x‖ ^ (((p : ℝ) ^ N)⁻¹)

def SharpCongruenceModPowP (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (j : ℕ) (x y : Cb), ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ (p : ℝ) ^ (-((p : ℝ) ^ j)) →
    ‖TD.sharp x - TD.sharp y‖ ≤ (p : ℝ) ^ (-((j : ℝ) + 1))

def sharpRootTsumModP (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (N : ℕ) {ι : Type} (a : ι → Cb), (∀ k, ‖a k‖ ≤ 1) → Tendsto a cofinite (𝓝 0) →
    ‖sharpRoot p TD N (∑' k, a k) - ∑' k, sharpRoot p TD N (a k)‖ ≤ (p : ℝ)⁻¹

def sharpRootMatrixMulModP (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (N : ℕ) {I : Type} (A B : I → I → Cb), isNullColMatrix A → isNullColMatrix B →
    (∀ i j, ‖A i j‖ ≤ 1) → (∀ i j, ‖B i j‖ ≤ 1) → ∀ i j,
      ‖sharpRoot p TD N (tsumMatrixMul A B i j) -
        tsumMatrixMul (fun i j => sharpRoot p TD N (A i j)) (fun i j => sharpRoot p TD N (B i j)) i j‖
        ≤ (p : ℝ)⁻¹

end Tilt

def fixedBasisBoundedCoords : Prop :=
  ∀ (H' : Subgroup (baseGaloisGroup p)) (Q : Finset (baseGaloisGroup p)) (d : ℕ) (b : Fin d → ℂ_[p]) (ep : ℝ),
    IsOpen (H' : Set (baseGaloisGroup p)) →
    (∀ x ∈ cyclotomicCharKer p, ∀ h ∈ H' ⊓ cyclotomicCharKer p, x * h * x⁻¹ ∈ H') →
    isCosetRepresentatives p H' Q → Q.card = d →
    (∀ i, ‖b i‖ ≤ 1 ∧ isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (b i)) → 0 ≤ ep →
    (p : ℝ) ^ (-ep) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (b i * b j)).det‖ →
    (∀ y : ℂ_[p], isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) y → ∃ c : Fin d → ℂ_[p],
      (∀ i, c i ∈ cyclotomicTowerClosure p ∧ ‖c i‖ ≤ (p : ℝ) ^ ep * ‖y‖) ∧ y = ∑ i, c i * b i) ∧
    ∀ c : Fin d → ℂ_[p], (∀ i, c i ∈ cyclotomicTowerClosure p) → ∑ i, c i * b i = 0 → c = 0

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
