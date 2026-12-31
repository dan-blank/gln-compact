import ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertSteps
import ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.SplitSlices
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

namespace QS
variable {G : Glob F k} (Q : QS G)
def nUp (n r c : ℕ) (z : Fin r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := Matrix.of fun i j =>
  if i = j then 1 else if h : j.val = c ∧ i.val < r then z ⟨i.val, h.2⟩ else 0
def colInt (n r c l : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Matrix (Fin n) (Fin n) Q.x.K → ℂ := fun s =>
  ∫ z in {z : (Fin r → Q.x.K) × (Fin r → Q.x.K) | ∀ i, ‖z.1 i‖ ≤ (Q.x.q : ℝ) ^ l ∧ ‖z.2 i‖ ≤ (Q.x.q : ℝ) ^ l},
    Φ ((Q.nUp n r c z.1)⁻¹ * s * Q.nUp n r c z.2) ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))
def natPhi (n r : ℕ) (lv : ℕ → ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Matrix (Fin n) (Fin n) Q.x.K → ℂ :=
  (List.range (n - r - 1)).foldl (fun Ψ i => Q.colInt n r (r + 1 + i) (lv i) Ψ) Φ
def latAvg (n r' L : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Matrix (Fin n) (Fin n) Q.x.K → ℂ := fun s =>
  ∫ z in {z : (Fin (r' + 1) → Q.x.K) × (Fin (r' + 1) → Q.x.K) | ∀ i, ‖z.1 i‖ ≤ (Q.x.q : ℝ) ^ L ∧ ‖z.2 i‖ ≤ (Q.x.q : ℝ) ^ L},
    (Q.D.ψ (z.2 (Fin.last r') - z.1 (Fin.last r')) : ℂ) *
      Φ ((Q.nUp n (r' + 1) (r' + 1) z.1)⁻¹ * s * Q.nUp n (r' + 1) (r' + 1) z.2)
    ∂((Measure.pi fun _ => Q.D.dx).prod (Measure.pi fun _ => Q.D.dx))
def sX (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := Matrix.of fun i j =>
  if i = j then 1 else if h : r ≤ i.val ∧ j.val < r then 2 * Q.dv * Q.e.f (X ⟨i.val - r, by omega⟩ ⟨j.val, h.2⟩) else 0
def lrU (n r : ℕ) (b : QL.Tri (n - r) → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := Matrix.of fun i j =>
  if i = j then 1 else if h : r ≤ i.val ∧ r ≤ j.val ∧ i.val < j.val then
    b ⟨(⟨i.val - r, by omega⟩, ⟨j.val - r, by omega⟩), by simp only [Fin.lt_def]; omega⟩ else 0
def SplitPartialOrbitalIntegral (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a₁ a₂ : Matrix (Fin r) (Fin r) Q.x.K) (xr : Fin r → Q.y.K) : ℂ :=
  ((‖a₁.det‖ * ‖a₂.det‖ : ℝ) : ℂ) ^ (((n : ℂ) - r - 1) / 2) *
  ∫ p : (Fin (n - r - 1) × Fin r → Q.y.K) × (QL.Tri (n - r) → Q.x.K),
    Φ ((Q.lrU n r p.2 * upperLeftBlockEmbed n a₁)⁻¹ * Q.sX n r (fun i => if h : i.val < n - r - 1 then (fun c => p.1 (⟨i.val, h⟩, c)) else xr) *
      upperLeftBlockEmbed n a₂) *
    conj ((Q.D.ψ (∑ q : QL.Tri (n - r), if q.1.1.val + 1 = q.1.2.val then p.2 q else 0) : ℂ))
    ∂((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.splitQuotientMeasure))
def SplitUnfoldedZetaIntegral (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₁ : Q.x.G r => LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₂ : Q.x.G r => ∫ b : QL.Tri r → Q.x.K,
    LocalCorrespondence.ev (fun c₁ : Q.x.G r => Q.SplitPartialOrbitalIntegral n r Φ c₁.val a₂.val (fun i => if i.val + 1 = r then 1 else 0) * W₁ c₁ * W₂ a₂ *
        ((‖c₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ s) (Q.uT b * a₁.val) ∂Measure.pi fun _ => Q.splitQuotientMeasure
def SplitDualZetaIntegral₂ (n r : ℕ) (W : Q.x.G n → Q.x.G n → ℂ) (W₁ W₂ : Q.x.G r → ℂ) (s : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₁ : Q.x.G r => LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₂ : Q.x.G r =>
    LocalCorrespondence.ev (fun g₁ => LocalCorrespondence.ev (fun g₂ => W g₁ g₂) (blockShiftPermMatrix n r * upperLeftBlockEmbed n a₂.val)) (blockShiftPermMatrix n r * upperLeftBlockEmbed n a₁.val) * W₁ a₁ * W₂ a₂ *
      ((‖a₁.val.det‖ * ‖a₂.val.det‖ : ℝ) : ℂ) ^ (s + ((n : ℂ) - r - 1) / 2)
end QS

open QS

end ArtinGalois.EllipticWhittakerLocal
