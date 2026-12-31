import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.UnramifiedExtension
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.BoundedMatrices.Statement

namespace AbsoluteGrothendieck.SenOperatorRankOne.Arch

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal MvPowerSeries Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev baseGaloisGroup : Type := padicInertiaSubgroup p

def cyclotomicCharKer : Subgroup (baseGaloisGroup p) := (inertiaCyclotomicChar p).ker

def cyclotomicCharCp (σ : baseGaloisGroup p) : ℂ_[p] :=
  algebraMap ℚ_[p] ℂ_[p] (((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])

def isFixedBySubgroup {X : Type} [MulAction (baseGaloisGroup p) X] (H : Subgroup (baseGaloisGroup p)) (x : X) : Prop :=
  ∀ σ ∈ H, σ • x = x

structure CyclotomicTiltData (Cb : Type) [NontriviallyNormedField Cb] [IsUltrametricDist Cb]
    [CompleteSpace Cb] [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb] where
  isom : ∀ (σ : baseGaloisGroup p) (x : Cb), ‖σ • x‖ = ‖x‖
  orbit_cont : ∀ x : Cb, Continuous fun σ : baseGaloisGroup p => σ • x
  sharp : Cb →* ℂ_[p]
  sharp_norm : ∀ x, ‖sharp x‖ = ‖x‖
  sharp_add : ∀ x y : Cb, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖sharp (x + y) - sharp x - sharp y‖ ≤ (p : ℝ)⁻¹
  sharp_equiv : ∀ (σ : baseGaloisGroup p) (x : Cb), sharp (σ • x) = σ • sharp x
  sharp_lift : ∀ y : ℂ_[p], ‖y‖ ≤ 1 → ∃ x : Cb, ‖x‖ ≤ 1 ∧ ‖sharp x - y‖ ≤ (p : ℝ)⁻¹
  eps : ℕ → Cb
  eps_pow : ∀ n, eps (n + 1) ^ p = eps n
  eps_sharp : ∀ n, sharp (eps n) ^ (p ^ n) = 1 ∧ (0 < n → sharp (eps n) ^ (p ^ (n - 1)) ≠ 1)
  eps_act : ∀ (σ : baseGaloisGroup p) (n a : ℕ), ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) = a → σ • eps n = eps n ^ a
  norm_eps_sub_one : ‖eps 0 - 1‖ = (p : ℝ) ^ (-((p : ℝ) / ((p : ℝ) - 1)))
  faithful : ∀ H1 : Subgroup (baseGaloisGroup p), IsOpen (H1 : Set (baseGaloisGroup p)) →
    ∀ σ ∈ cyclotomicCharKer p, σ ∉ H1 → ∃ x : Cb, isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) x ∧ σ • x ≠ x

section Deriv

variable {I : Type}

def vectorSupNorm (v : I → ℂ_[p]) : ℝ := ⨆ i, ‖v i‖

def tendstoZeroCofinite (v : I → ℂ_[p]) : Prop := Tendsto v cofinite (𝓝 0)

def semilinearMatrixAction (V : baseGaloisGroup p → I → I → ℂ_[p]) (σ : baseGaloisGroup p) (v : I → ℂ_[p]) : I → ℂ_[p] :=
  fun i => ∑' j, V σ i j * σ • v j

def infiniteMatrixMulVec (A : I → I → ℂ_[p]) (v : I → ℂ_[p]) : I → ℂ_[p] := fun i => ∑' j, A i j * v j

def hasSenDerivAt (H : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p]) (v w : I → ℂ_[p]) :
    Prop :=
  tendstoZeroCofinite p w ∧ ∃ Hv : Subgroup (baseGaloisGroup p), IsOpen (Hv : Set (baseGaloisGroup p)) ∧ Hv ≤ H ∧
    (∀ σ ∈ Hv, inertiaCyclotomicChar p σ = 1 → semilinearMatrixAction p V σ v = v) ∧
    Tendsto (fun σ => vectorSupNorm p (fun i =>
        (cyclotomicCharCp p σ - 1)⁻¹ * (semilinearMatrixAction p V σ v i - v i) - w i))
      (𝓝[{σ | σ ∈ Hv ∧ inertiaCyclotomicChar p σ ≠ 1}] 1) (𝓝 0)

def isSenDerivMatrix (H : Subgroup (baseGaloisGroup p)) (V : baseGaloisGroup p → I → I → ℂ_[p])
    (Th : I → I → ℂ_[p]) : Prop :=
  (∀ v w, tendstoZeroCofinite p v → hasSenDerivAt p H V v w → w = infiniteMatrixMulVec p Th v) ∧
  ∀ v, tendstoZeroCofinite p v → ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (a : Fin k → ℂ_[p]) (u : Fin k → I → ℂ_[p]),
    (∀ l, tendstoZeroCofinite p (u l) ∧ ∃ w, hasSenDerivAt p H V (u l) w) ∧
    vectorSupNorm p (v - ∑ l, a l • u l) < ε

def isIntegralContinuousCocycle {K : Type} [NormedField K] [MulSemiringAction (baseGaloisGroup p) K]
    (H : Subgroup (baseGaloisGroup p)) (U : baseGaloisGroup p → I → I → K) : Prop :=
  (∀ σ ∈ H, isNullColMatrix (U σ) ∧ ∀ i j, ‖U σ i j‖ ≤ 1) ∧
  (∀ σ ∈ H, ∀ τ ∈ H, U (σ * τ) = tsumMatrixMul (U σ) (fun i j => σ • U τ i j)) ∧
  Tendsto (fun σ => matrixSupNorm (U σ - infiniteIdentityMatrix)) (𝓝[(H : Set (baseGaloisGroup p))] 1) (𝓝 0)

end Deriv

section Steps

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

def primeToPRootsOfUnity : Set Cb := {c | ∃ m : ℕ, 0 < m ∧ ¬ p ∣ m ∧ c ^ m = 1}

def tateSenTraceCp : Prop :=
  ∀ (c1 : ℝ), 0 < c1 → ∀ H1 H2 : Subgroup (baseGaloisGroup p), IsOpen (H1 : Set (baseGaloisGroup p)) → H1 ≤ H2 →
    (∀ g ∈ H2, ∀ h ∈ H1, g * h * g⁻¹ ∈ H1) →
    ∃ α : ℂ_[p], isFixedBySubgroup p (H1 ⊓ cyclotomicCharKer p) α ∧ ‖α‖ ≤ (p : ℝ) ^ c1 ∧
      ∃ Q : Finset (baseGaloisGroup p), (∀ q ∈ Q, q ∈ H2 ⊓ cyclotomicCharKer p) ∧
        (∀ g ∈ H2 ⊓ cyclotomicCharKer p, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H1) ∧ ∑ q ∈ Q, q • α = 1

def unitDescentWeakBound : Prop :=
  ∀ (M : Type) [NormedRing M] [NormOneClass M] [IsUltrametricDist M] [CompleteSpace M]
    (γ : M ≃+* M) (Mm : Subring M) (R : M →+ M) (C₂ C₃ β : ℝ) (U : M),
    (∀ x, ‖γ x‖ = ‖x‖) → IsClosed (Mm : Set M) →
    (∀ x, R x ∈ Mm) → (∀ x, ‖R x‖ ≤ C₂ * ‖x‖) →
    (∀ x, ∃ V, x - R x = V - γ V ∧ ‖V‖ ≤ C₂ * C₃ * ‖x‖) →
    1 ≤ C₂ → 1 ≤ C₃ → 0 ≤ β → C₂ ^ 2 * C₃ * β < 1 → ‖U - 1‖ ≤ β →
    ∃ X : M, ‖X‖ ≤ C₂ * C₃ * β ∧ IsUnit (1 + X) ∧
      ∃ Y ∈ Mm, (1 + X) * Y = U * γ (1 + X) ∧ ‖Y - 1‖ ≤ C₂ * β

def TiltCongruentCocyclesDerivatives (TD : CyclotomicTiltData p Cb) : Prop :=
  ∀ (I : Type) [Nonempty I] (H : Subgroup (baseGaloisGroup p)) (Ub : baseGaloisGroup p → I → I → Cb)
    (Un : ℕ → baseGaloisGroup p → I → I → ℂ_[p]),
    IsOpen (H : Set (baseGaloisGroup p)) → isIntegralContinuousCocycle p H Ub → (∀ n, isIntegralContinuousCocycle p H (Un n)) →
    (∀ n, ∀ σ ∈ H, ∀ i j, ‖Un n σ i j -
      TD.sharp ((iterateFrobeniusEquiv Cb p (n + 2)).symm (Ub σ i j))‖ ≤ (p : ℝ)⁻¹) →
    ∃ c : ℝ, ∀ n : ℕ, ∃ Th : I → I → ℂ_[p], isNullColMatrix Th ∧
      matrixSupNorm Th ≤ (p : ℝ) ^ ((n : ℝ) + c) ∧ isSenDerivMatrix p H (Un n) Th

end Steps

end

end AbsoluteGrothendieck.SenOperatorRankOne.Arch
