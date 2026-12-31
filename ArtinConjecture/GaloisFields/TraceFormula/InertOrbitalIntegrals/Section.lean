import ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.FoldingSteps
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

namespace QL
variable {G : Glob F k} (Q : QL G)
abbrev TA (n r : ℕ) : Type := {p : Fin (n - r) × Fin (n - r) // p.1 < p.2 ∧ p.2.val < n - 2 * r}
abbrev UpperTriangularTailIndex (n r : ℕ) : Type := {p : Fin (n - r) × Fin (n - r) // p.1 < p.2 ∧ n - 2 * r ≤ p.2.val}
def uR (n r : ℕ) (bA : TA n r → Q.y.K) (bB : UpperTriangularTailIndex n r → Q.x.K) (z : Fin r × Fin (n - r - 1) → Q.x.K) :
    Matrix (Fin n) (Fin n) Q.x.K := of fun i j =>
  if i = j then 1 else
  if h : r ≤ i.val ∧ r ≤ j.val ∧ i.val < j.val then
    (if h2 : j.val - r < n - 2 * r then
      Q.δv * Q.e.f (bA ⟨(⟨i.val - r, by omega⟩, ⟨j.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, by simp only; omega⟩)
    else bB ⟨(⟨i.val - r, by omega⟩, ⟨j.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, by simp only; omega⟩)
  else if h : i.val < r ∧ r + 1 ≤ j.val then z (⟨i.val, h.1⟩, ⟨j.val - r - 1, by omega⟩) else 0
def eR (n r : ℕ) : Fin (n - r) → Fin r → Q.y.K := fun i c => if i.val = n - 2 * r + c.val then 1 else 0
def OrbitalIntegral₂ (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a : Matrix (Fin r) (Fin r) Q.x.K) : ℂ :=
  ∫ p : (TA n r → Q.y.K) × ((UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)),
    Φ (Q.act (Q.sX n r (Q.eR n r)) (Q.uR n r p.1 p.2.1 p.2.2 * Q.ul n a)) * conj (Q.inertSuperdiagonalCharacter (Q.uR n r p.1 p.2.1 p.2.2))
    ∂((Measure.pi fun _ => Q.Dy.dx).prod ((Measure.pi fun _ => Q.Dx.dx).prod (Measure.pi fun _ => Q.Dx.dx)))
def OrbitalZetaIntegral (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W' : Q.x.G r → ℂ) (s : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.Dx fun a : Q.x.G r => Q.OrbitalIntegral₂ n r Φ a.val * W' a * Q.absDetPow a (s - ((n : ℂ) - r - 1) / 2)
def TwistedColumnLatticeAverage (n r' L : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Matrix (Fin n) (Fin n) Q.x.K → ℂ := fun s' =>
  ∫ z in {z : Fin (r' + 1) → Q.x.K | ∀ i, ‖z i‖ ≤ (Q.x.q : ℝ) ^ L},
    (Q.Dx.ψ (-(z (Fin.last r'))) : ℂ) * Φ (Q.act s' (Q.nUp n (r' + 1) (r' + 1) z)) ∂Measure.pi fun _ => Q.Dx.dx
end QL

def InertZetaUnfolding : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∃ (c : Fin 3 → kˣ) (j : ℤ) (M₀ : ℝ),
    ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (σ' : LocalCorrespondence.Irr Q.x (r' + 1)) (ωP : Q.x.Kˣ →* ℂˣ), σ'.Generic → HasExponentsBelowHalf σ' → σ'.IsCentralCharacter ωP →
    ∀ W' ∈ σ'.Wh Q.Dx.ψ⁻¹, ∀ s : ℂ, M₀ ≤ s.re →
      ∃ J, HasSum (fun t : ℤ => Q.slice (m + 1) (r' + 1) Φ t W' s) J ∧
        Integrable (fun z : Fin (r' + 1) → Q.x.K => Q.OrbitalZetaIntegral (m + 1) (r' + 1) (Q.trS (Q.nUp (m + 1) (r' + 1) (r' + 1) z) Φ) W' s *
          (Q.Dx.ψ (-(z (Fin.last r'))) : ℂ)) (Measure.pi fun _ => Q.Dx.dx) ∧
        J = Q.inertProportionalityFactor c j lam ωP s * ∫ z, Q.OrbitalZetaIntegral (m + 1) (r' + 1) (Q.trS (Q.nUp (m + 1) (r' + 1) (r' + 1) z) Φ) W' s *
          (Q.Dx.ψ (-(z (Fin.last r'))) : ℂ) ∂Measure.pi fun _ => Q.Dx.dx

def InertLatticeAverageFubini : Prop := ∀ (G : Glob F k) (m r' : ℕ), 2 * (r' + 1) < m + 1 → ∀ (Q : QL G), IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy →
  ∃ M₀ : ℝ, ∀ (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (σ' : LocalCorrespondence.Irr Q.x (r' + 1)), σ'.Generic → HasExponentsBelowHalf σ' → ∀ W' ∈ σ'.Wh Q.Dx.ψ⁻¹, ∀ (L : ℕ) (s : ℂ), M₀ ≤ s.re →
      Q.OrbitalZetaIntegral (m + 1) (r' + 1) (Q.TwistedColumnLatticeAverage (m + 1) r' L Φ) W' s =
        ∫ z in {z : Fin (r' + 1) → Q.x.K | ∀ i, ‖z i‖ ≤ (Q.x.q : ℝ) ^ L},
          Q.OrbitalZetaIntegral (m + 1) (r' + 1) (Q.trS (Q.nUp (m + 1) (r' + 1) (r' + 1) z) Φ) W' s * (Q.Dx.ψ (-(z (Fin.last r'))) : ℂ)
          ∂Measure.pi fun _ => Q.Dx.dx

def InertZetaUnfoldingOfGauge : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  WGaugeUSt → InertZetaUnfolding (F := F) (k := k)
def InertLatticeFubiniOfGauge : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k],
  WGaugeUSt → InertLatticeAverageFubini (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
