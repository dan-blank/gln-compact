import Mathlib
import Reciprocity.RegularWeight.RigidGeometry.TateSeries.IdentityTheorem

noncomputable section
namespace ChangeOfWeight

section
variable {A : Type} [CommRing A] {ι : Type}
def weightedDegree (w : ι → ℕ) (j : ι →₀ ℕ) : ℕ := j.sum fun i k => w i * k
def HasWeightedBound (ϖ : A) (w : ι → ℕ) (d : ℕ) (f : MvPowerSeries ι A) : Prop :=
  ∀ j : ι →₀ ℕ, MvPowerSeries.coeff j f ∈ Ideal.span {ϖ ^ (weightedDegree w j - d)}
def psub (f : MvPowerSeries ι A) (a : ι → A) (y : ι → MvPowerSeries ι A) (S : Finset (ι →₀ ℕ)) :
    MvPowerSeries ι A :=
  ∑ j ∈ S, MvPowerSeries.C (MvPowerSeries.coeff j f) * j.prod fun i k => (MvPowerSeries.C (a i) + y i) ^ k
end

namespace T
def WtInv : Prop := ∀ (A : Type) [CommRing A] (ι : Type) [Fintype ι] (ϖ : A) (w : ι → ℕ) (u₀ : Aˣ)
  (v : MvPowerSeries ι A), IsAdicComplete (Ideal.span {ϖ}) A → HasWeightedBound ϖ w 0 v →
  (∀ j, MvPowerSeries.coeff j v ∈ Ideal.span {ϖ}) →
  ∃ u' : MvPowerSeries ι A, (MvPowerSeries.C (u₀ : A) + v) * (MvPowerSeries.C ((u₀⁻¹ : Aˣ) : A) + u') = 1 ∧
    HasWeightedBound ϖ w 0 u' ∧ ∀ j, MvPowerSeries.coeff j u' ∈ Ideal.span {ϖ}
end T

section
variable {O : Type} [CommRing O] {m : ℕ}
abbrev PositiveRoot (m : ℕ) : Type := {p : Fin m × Fin m // p.1 < p.2}
def PositiveRoot.ht (α : PositiveRoot m) : ℕ := (α.1.2 : ℕ) - α.1.1
def uS (ϖ : O) (s : ℕ) {R : Type} [CommRing R] [Algebra O R] (y : PositiveRoot m → R) : Matrix (Fin m) (Fin m) R :=
  fun i j => if i = j then 1 else if h : i < j then algebraMap O R (ϖ ^ (s * ((j : ℕ) - i))) * y ⟨(i, j), h⟩ else 0
end

namespace T
def ClaimMat : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (m : ℕ) (ϖ : O) (s : ℕ),
  IsAdicComplete (Ideal.span {ϖ}) O → ϖ ∈ IsLocalRing.maximalIdeal O → 1 ≤ s →
  ∀ (γ n₀ : Matrix (Fin m) (Fin m) O), IsUnit γ.det → (∀ i j, j < i → γ i j ∈ Ideal.span {ϖ}) →
    n₀.IsUpperTriangular → (∀ i, n₀ i i = 1) →
  ∃ (n₁ : Matrix (Fin m) (Fin m) O) (a : PositiveRoot m → O) (z : PositiveRoot m → MvPowerSeries (PositiveRoot m) O)
    (b : Matrix (Fin m) (Fin m) (MvPowerSeries (PositiveRoot m) O)) (u : Fin m → Oˣ) (v : Fin m → MvPowerSeries (PositiveRoot m) O),
    n₁.IsUpperTriangular ∧ (∀ i, n₁ i i = 1) ∧
    (∀ α, HasWeightedBound ϖ PositiveRoot.ht (PositiveRoot.ht α) (z α) ∧ MvPowerSeries.constantCoeff (z α) = 0) ∧
    b.IsLowerTriangular ∧ (∀ i, b i i = MvPowerSeries.C ((u i : O)) * (1 + v i)) ∧
    (∀ i, MvPowerSeries.constantCoeff (v i) = 0 ∧
      ∀ j, MvPowerSeries.coeff j (v i) ∈ Ideal.span {ϖ ^ (s * weightedDegree PositiveRoot.ht j)}) ∧
    (γ.map MvPowerSeries.C) * (n₀.map MvPowerSeries.C) * uS ϖ s (fun α => MvPowerSeries.X α) =
      (n₁.map MvPowerSeries.C) * uS ϖ s (fun α => MvPowerSeries.C (a α) + z α) * b
end T

namespace T
def EvSub : Prop := ∀ (O A : Type) [CommRing O] [CommRing A] [IsLocalRing A] [Algebra O A] (ι : Type) [Fintype ι]
  (ϖ : O) (w : ι → ℕ) (d : ℕ) (f : MvPowerSeries ι A) (a : ι → O) (z : ι → MvPowerSeries ι O),
  IsAdicComplete (IsLocalRing.maximalIdeal A) A → IsAdicComplete (Ideal.span {ϖ}) O →
  algebraMap O A ϖ ∈ IsLocalRing.maximalIdeal A → (∀ i, 0 < w i) →
  ChangeOfWeight.TateRestrictedSeries.IsRes (IsLocalRing.maximalIdeal A) f →
  (∀ i, HasWeightedBound ϖ w (w i) (z i) ∧ MvPowerSeries.constantCoeff (z i) = 0) →
  ∃ g : MvPowerSeries ι A, ChangeOfWeight.TateRestrictedSeries.IsRes (IsLocalRing.maximalIdeal A) g ∧
    (HasWeightedBound (algebraMap O A ϖ) w d f → HasWeightedBound (algebraMap O A ϖ) w d g) ∧
    ∀ x : ι → O, ChangeOfWeight.TateRestrictedSeries.evF (IsLocalRing.maximalIdeal A) g (fun i => algebraMap O A (x i)) =
      ChangeOfWeight.TateRestrictedSeries.evF (IsLocalRing.maximalIdeal A) f
        (fun i => algebraMap O A (a i + ChangeOfWeight.TateRestrictedSeries.evF (Ideal.span {ϖ}) (z i) x))
end T
end ChangeOfWeight
