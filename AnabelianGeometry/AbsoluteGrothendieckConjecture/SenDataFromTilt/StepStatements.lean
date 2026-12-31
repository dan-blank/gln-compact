import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs

namespace AbsoluteGrothendieck.SenDataFromTilt.Arch

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev cyclotomicCharValue (σ : baseGaloisGroup p) : ℤ_[p] := ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p])

def cyclotomicLevelClosure (l : ℕ) : Set ℂ_[p] :=
  {x | ∀ σ : baseGaloisGroup p, ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(l : ℤ)) → σ • x = x}

def cyclotomicTowerClosure : Set ℂ_[p] := {x | isFixedBySubgroup p (cyclotomicCharKer p) x}

section CharP

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def isCosetRepresentatives (H : Subgroup (baseGaloisGroup p)) (Q : Finset (baseGaloisGroup p)) : Prop :=
  (∀ q ∈ Q, q ∈ cyclotomicCharKer p) ∧ ∀ g ∈ cyclotomicCharKer p, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H

def tiltIntegralFixedFamily (_TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ H : Subgroup (baseGaloisGroup p), IsOpen (H : Set (baseGaloisGroup p)) →
    (∀ g ∈ cyclotomicCharKer p, ∀ h ∈ H ⊓ cyclotomicCharKer p, g * h * g⁻¹ ∈ H) →
    ∃ (d : ℕ) (Q : Finset (baseGaloisGroup p)) (e' : Fin d → Cb) (ep : ℝ),
      isCosetRepresentatives p H Q ∧ Q.card = d ∧ (∀ i, ‖e' i‖ ≤ 1 ∧ isFixedBySubgroup p (H ⊓ cyclotomicCharKer p) (e' i)) ∧
      0 ≤ ep ∧ ep < 1 / 8 ∧
      (p : ℝ) ^ (-ep) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (e' i * e' j)).det‖

end CharP

def padicIntReduction (K : Type) [Field K] [CharP K p] : ℤ_[p] →+* K :=
  (ZMod.castHom (dvd_refl p) K).comp PadicInt.toZMod

def substitutionMatrix₂ {K : Type} [Field K] {R : ℕ} (v sv : K)
    (A : Matrix (Fin R) (Fin R) (MvPowerSeries (Fin 1) K)) (P : MvPowerSeries (Fin 1) K) :
    Fin R × ℕ → Fin R × ℕ → K :=
  fun a b => v ^ a.2 * MvPowerSeries.coeff (Finsupp.single (0 : Fin 1) a.2)
    (A a.1 b.1 * MvPowerSeries.C (sv ^ b.2)⁻¹ * P ^ b.2)

section Bridge

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def sharpRadiusElement (TD : CyclotomicTiltData p Cb) (vb : Cb) (n : ℕ) : ℂ_[p] :=
  TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm vb)

def untiltCocycle (TD : CyclotomicTiltData p Cb) {R : ℕ}
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntSeries p)) (vb : Cb) (n : ℕ) :
    baseGaloisGroup p → Fin R × ℕ → Fin R × ℕ → ℂ_[p] :=
  fun σ => substitutionMatrix₂ (sharpRadiusElement p TD vb n) (σ • sharpRadiusElement p TD vb n)
    ((U σ).map (MvPowerSeries.map (rankOneBaseCp p).ι)) (padicBinomialSeries₂ (rankOneBaseCp p).ι (cyclotomicCharValue p σ) - 1)

end Bridge

def seqToPowerSeries {R : ℕ} (c : ℂ_[p]) (v : Fin R × ℕ → ℂ_[p]) : Fin R → (rankOneBaseCp p).PS :=
  fun i => (fun m : Fin 1 →₀ ℕ => v (i, m 0) * (c ^ m 0)⁻¹ : MvPowerSeries (Fin 1) ℂ_[p])

def cyclotomicTateSenProjection : Prop :=
  ∀ (l : ℕ) (γ : baseGaloisGroup p), 1 ≤ l → ‖cyclotomicCharValue p γ - 1‖ = (p : ℝ) ^ (-(l : ℤ)) →
    ∃ R : ℂ_[p] →+ ℂ_[p],
      (∀ x ∈ cyclotomicTowerClosure p, R x ∈ cyclotomicLevelClosure p l) ∧ (∀ x ∈ cyclotomicLevelClosure p l, R x = x) ∧
      (∀ x ∈ cyclotomicTowerClosure p, R (γ • x) = γ • R x) ∧
      (∀ x ∈ cyclotomicTowerClosure p, ‖R x‖ ≤ (p : ℝ) ^ (1 / ((p : ℝ) ^ (l - 1) * ((p : ℝ) - 1))) * ‖x‖) ∧
      ∀ x ∈ cyclotomicTowerClosure p, ∃ V ∈ cyclotomicTowerClosure p, x - R x = V - γ • V ∧
        ‖V‖ ≤ (p : ℝ) ^ (1 / ((p : ℝ) ^ (l - 1) * ((p : ℝ) - 1))) *
          ((p : ℝ) ^ (1 / ((p : ℝ) ^ (l - 1) * ((p : ℝ) - 1))) * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) *
            ‖x‖

def untiltBasisConclusion {I : Type} (H' : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p])
    (g : baseGaloisGroup p) (Bt Bt'' : I → I → ℂ_[p]) {d : ℕ} (Q : Finset (baseGaloisGroup p))
    (b : Fin d → ℂ_[p]) (ep : ℝ) : Prop :=
  isNullColMatrix Bt ∧ isNullColMatrix Bt'' ∧ tsumMatrixMul Bt Bt'' = infiniteIdentityMatrix ∧ tsumMatrixMul Bt'' Bt = infiniteIdentityMatrix ∧
  matrixSupNorm (Bt - infiniteIdentityMatrix) < 1 ∧ matrixSupNorm (Bt'' - infiniteIdentityMatrix) < 1 ∧
  (∀ σ ∈ H', ‖cyclotomicCharValue p σ - 1‖ ≤ ‖cyclotomicCharValue p g - 1‖ →
    matrixSupNorm (tsumMatrixMul Bt'' (tsumMatrixMul (V σ) (fun i j => σ • Bt i j)) - infiniteIdentityMatrix) ≤ (p : ℝ)⁻¹) ∧
  Tendsto (fun τ => matrixSupNorm (tsumMatrixMul Bt'' (tsumMatrixMul (V τ) (fun i j => τ • Bt i j)) - infiniteIdentityMatrix))
    (𝓝[((H' ⊓ cyclotomicCharKer p : Subgroup (baseGaloisGroup p)) : Set (baseGaloisGroup p))] 1) (𝓝 0) ∧
  isCosetRepresentatives p H' Q ∧ Q.card = d ∧
  (∀ i, ‖b i‖ ≤ 1 ∧ isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (b i) ∧ ‖g • b i - b i‖ ≤ (p : ℝ)⁻¹) ∧
  0 ≤ ep ∧ ep < 1 / 8 ∧
  (p : ℝ) ^ (-ep) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (b i * b j)).det‖

section Transfer

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def untiltTransfer (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (I : Type) [Nonempty I] (H : Subgroup (baseGaloisGroup p)) (Ub : baseGaloisGroup p → I → I → Cb)
    (Un : ℕ → baseGaloisGroup p → I → I → ℂ_[p]),
    IsOpen (H : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H Ub → (∀ n, isIntegralContinuousCocycle p H (Un n)) →
    (∀ n, ∀ σ ∈ H, ∀ i j, ‖Un n σ i j -
      TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm (Ub σ i j))‖ ≤ (p : ℝ)⁻¹) →
    ∀ (H' : Subgroup (baseGaloisGroup p)) (γ : baseGaloisGroup p) (m c' : ℕ) (B B' : I → I → Cb)
      (d : ℕ) (Q : Finset (baseGaloisGroup p)) (e' : Fin d → Cb) (ep : ℝ),
    IsOpen (H' : Set (baseGaloisGroup p)) → H' ≤ H → γ ∈ H' → 1 ≤ m →
    ‖cyclotomicCharValue p γ - 1‖ = (p : ℝ) ^ (-(m : ℤ)) →
    (∀ σ ∈ H', ‖cyclotomicCharValue p σ - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ))) →
    isNullColMatrix B → isNullColMatrix B' → tsumMatrixMul B B' = infiniteIdentityMatrix → tsumMatrixMul B' B = infiniteIdentityMatrix →
    matrixSupNorm (B - infiniteIdentityMatrix) < 1 → matrixSupNorm (B' - infiniteIdentityMatrix) < 1 →
    (∀ σ ∈ H', inertiaCyclotomicChar p σ = 1 → tsumMatrixMul (Ub σ) (fun i j => σ • B i j) = B) →
    (∀ k : ℕ, matrixSupNorm (tsumMatrixMul B' (tsumMatrixMul (Ub (γ ^ (p ^ (k + c'))))
      (fun i j => γ ^ (p ^ (k + c')) • B i j)) - infiniteIdentityMatrix) ≤ (p : ℝ) ^ (-((p : ℝ) ^ k))) →
    (∀ g ∈ cyclotomicCharKer p, ∀ h ∈ H' ⊓ cyclotomicCharKer p, g * h * g⁻¹ ∈ H') →
    isCosetRepresentatives p H' Q → Q.card = d →
    (∀ i, ‖e' i‖ ≤ 1 ∧ isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (e' i)) → 0 ≤ ep → ep < 1 / 8 →
    (p : ℝ) ^ (-ep) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (e' i * e' j)).det‖ →
    (∀ (k : ℕ) (i : Fin d), ‖γ ^ (p ^ (k + c')) • e' i - e' i‖ ≤ (p : ℝ) ^ (-((p : ℝ) ^ k))) →
    ∀ n : ℕ, ∃ Bt'' : I → I → ℂ_[p],
      untiltBasisConclusion p H' (Un n) (γ ^ (p ^ (n + 2 + c')))
        (fun i j => TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm (B i j))) Bt'' Q
        (fun i => TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm (e' i))) ep

end Transfer

end

end AbsoluteGrothendieck.SenDataFromTilt.Arch
