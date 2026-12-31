import ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.Section
import ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.LatticeLevels
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF QS

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

namespace QS
variable {G : Glob F k} (Q : QS G)
def splitUnipotentSection (n r : ℕ) (bA : QL.TA n r → Q.x.K) (bB : QL.UpperTriangularTailIndex n r → Q.x.K) (z : Fin r × Fin (n - r - 1) → Q.x.K) :
    Matrix (Fin n) (Fin n) Q.x.K := of fun i j =>
  if i = j then 1 else
  if h : r ≤ i.val ∧ r ≤ j.val ∧ i.val < j.val then
    (if h2 : j.val - r < n - 2 * r then
      bA ⟨(⟨i.val - r, by omega⟩, ⟨j.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, by simp only; omega⟩
    else bB ⟨(⟨i.val - r, by omega⟩, ⟨j.val - r, by omega⟩), by simp only [Fin.lt_def]; omega, by simp only; omega⟩)
  else if h : i.val < r ∧ r + 1 ≤ j.val then z (⟨i.val, h.1⟩, ⟨j.val - r - 1, by omega⟩) else 0
def splitOrbitalSuperdiagonalCharacter {n : ℕ} (u : Matrix (Fin n) (Fin n) Q.x.K) : ℂ :=
  (Q.D.ψ (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then u i j else 0) : ℂ)
def eRS (n r : ℕ) : Fin (n - r) → Fin r → Q.y.K := fun i c => if i.val = n - 2 * r + c.val then 1 else 0
def eLastS (r : ℕ) : Fin r → Q.y.K := fun i => if i.val + 1 = r then 1 else 0
def OrS (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) : ℂ :=
  ∫ p : (QL.TA n r → Q.x.K) × (((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K)) ×
      ((QL.UpperTriangularTailIndex n r → Q.x.K) × (Fin r × Fin (n - r - 1) → Q.x.K))),
    Φ ((Q.splitUnipotentSection n r p.1 p.2.1.1 p.2.1.2 * upperLeftBlockEmbed n a₁)⁻¹ * Q.sX n r (Q.eRS n r) * (Q.splitUnipotentSection n r 0 p.2.2.1 p.2.2.2 * upperLeftBlockEmbed n a₂)) *
      conj (Q.splitOrbitalSuperdiagonalCharacter (Q.splitUnipotentSection n r p.1 p.2.1.1 p.2.1.2)) * Q.splitOrbitalSuperdiagonalCharacter (Q.splitUnipotentSection n r 0 p.2.2.1 p.2.2.2)
    ∂((Measure.pi fun _ => Q.splitQuotientMeasure).prod
      (((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx)).prod
        ((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))))
def SplitOrbitalZetaIntegral (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₁ : Q.x.G r => LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₂ : Q.x.G r =>
    Q.OrS n r Φ a₁.val a₂.val * W₁ a₁ * W₂ a₂ * ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ (s - ((n : ℂ) - r - 1) / 2)
def twoSidedTranslate {n : ℕ} (g₁ g₂ : Matrix (Fin n) (Fin n) Q.x.K) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) :
    Matrix (Fin n) (Fin n) Q.x.K → ℂ := fun s => Φ (g₁⁻¹ * s * g₂)
end QS

end ArtinGalois.EllipticWhittakerLocal
