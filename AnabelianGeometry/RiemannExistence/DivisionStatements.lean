import AnabelianGeometry.RiemannExistence.IntegralFunctionRing

noncomputable section

namespace NonPolarizableAndCovers
open MvPolynomial

def FibreDiscriminant {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} (p : Y → NonvanishingLocus₃ h) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (f : Y → ℂ) (x : NonvanishingLocus₃ h) : ℂ :=
  ((hfin x).toFinset.val.map (fun y => Polynomial.X - Polynomial.C (f y))).prod.discr

def HasDisc {n : ℕ} {h : MvPolynomial (Fin n) ℂ} {Y : Type} (p : Y → NonvanishingLocus₃ h) (hfin : ∀ x, (p ⁻¹' {x}).Finite)
    (f : Y → ℂ) (D : MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ N : ℕ, ∀ x : NonvanishingLocus₃ h, FibreDiscriminant p hfin f x = eval (x : Fin n → ℂ) D / eval (x : Fin n → ℂ) h ^ N

end NonPolarizableAndCovers

namespace NonPolarizableAndCovers

def P9b : Prop := ∀ {m a : ℕ} (r : Fin a → (Fin m → ℂ) → ℂ), (∀ i, Continuous (r i)) → ∀ σ0 : Fin m → ℂ,
  Function.Injective (fun i => r i σ0) → (∀ i, r i σ0 ≠ 0) →
  ∃ N ∈ nhds σ0, Convex ℝ N ∧ ∃ Ψ : {q : (Fin m → ℂ) × ℂ // q.1 ∈ N ∧ ∀ i, q.2 ≠ r i q.1} ≃ₜ
      (N × {z : ℂ // ∀ i, z ≠ r i σ0}),
    (∀ q, ((Ψ q).1 : Fin m → ℂ) = q.1.1) ∧ ∀ q, q.1.2 = 0 → ((Ψ q).2 : ℂ) = 0

def P9c : Prop := ∀ {m : ℕ} {F Yt W : Type} [TopologicalSpace F] [TopologicalSpace Yt] [TopologicalSpace W]
  (N : Set (Fin m → ℂ)) (q : Yt → N × F) (π : W → N × F), IsCoveringMap q → IsCoveringMap π → Convex ℝ N →
  ∀ (σ1 : N) (φ1 : {y : Yt // (q y).1 = σ1} → W), Continuous φ1 → (∀ y, π (φ1 y) = q y.1) →
  ∃ Φ : Yt → W, Continuous Φ ∧ (∀ y, π (Φ y) = q y) ∧ ∀ y, Φ y.1 = φ1 y

end NonPolarizableAndCovers
