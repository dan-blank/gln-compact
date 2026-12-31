import ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.LocalFactors
import ArtinConjecture.GaloisFields.PadicGroups.WhittakerFunctions.LatticeAveraging
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence LocalCorrespondence.LF

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

namespace QL
variable {G : Glob F k} (Q : QL G)
def nUp (n r c : ℕ) (z : Fin r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := Matrix.of fun i j =>
  if i = j then 1 else if h : j.val = c ∧ i.val < r then z ⟨i.val, h.2⟩ else 0
def trS {n : ℕ} (g : Matrix (Fin n) (Fin n) Q.x.K) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) :
    Matrix (Fin n) (Fin n) Q.x.K → ℂ := fun s => Φ (Q.act s g)
def colInt (n r c l : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Matrix (Fin n) (Fin n) Q.x.K → ℂ := fun s =>
  ∫ z in {z : Fin r → Q.x.K | ∀ i, ‖z i‖ ≤ (Q.x.q : ℝ) ^ l}, Φ (Q.act s (Q.nUp n r c z)) ∂Measure.pi fun _ => Q.Dx.dx
def natPhi (n r : ℕ) (lv : ℕ → ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) : Matrix (Fin n) (Fin n) Q.x.K → ℂ :=
  (List.range (n - r - 1)).foldl (fun Ψ i => Q.colInt n r (r + 1 + i) (lv i) Ψ) Φ
def sX (n r : ℕ) (X : Fin (n - r) → Fin r → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := Matrix.of fun i j =>
  if i = j then 1 else if h : r ≤ i.val ∧ j.val < r then 2 * Q.δv * Q.e.f (X ⟨i.val - r, by omega⟩ ⟨j.val, h.2⟩) else 0
def lrU (n r : ℕ) (b : Tri (n - r) → Q.y.K) : Matrix (Fin n) (Fin n) Q.x.K := Matrix.of fun i j =>
  if i = j then 1 else if h : r ≤ i.val ∧ r ≤ j.val ∧ i.val < j.val then
    Q.δv * Q.e.f (b ⟨(⟨i.val - r, by omega⟩, ⟨j.val - r, by omega⟩), by simp only [Fin.lt_def]; omega⟩) else 0
def InertPartialOrbitalIntegral (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a : Matrix (Fin r) (Fin r) Q.x.K) (xr : Fin r → Q.y.K) : ℂ :=
  ((‖a.det‖ : ℝ) : ℂ) ^ (((n : ℂ) - r - 1) / 2) *
  ∫ p : (Fin (n - r - 1) × Fin r → Q.y.K) × (Tri (n - r) → Q.y.K),
    Φ (Q.act (Q.sX n r (fun i => if h : i.val < n - r - 1 then (fun c => p.1 (⟨i.val, h⟩, c)) else xr))
      (Q.lrU n r p.2 * Q.ul n a)) *
    conj ((Q.Dy.ψ (∑ q : Tri (n - r), if q.1.1.val + 1 = q.1.2.val then p.2 q else 0) : ℂ))
    ∂((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.Dy.dx))
def eLast (r : ℕ) : Fin r → Q.y.K := fun i => if i.val + 1 = r then 1 else 0
def eFirst (r : ℕ) : Fin r → Q.y.K := fun i => if i.val = 0 then 1 else 0
def InertUnfoldedZetaIntegral (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (W' : Q.x.G r → ℂ) (s : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.Dx fun a : Q.x.G r => ∫ b : Tri r → Q.y.K,
    LocalCorrespondence.ev (fun a' : Q.x.G r => Q.InertPartialOrbitalIntegral n r Φ a'.val (Q.eLast r) * W' a' * Q.absDetPow a' s) (Q.unipotentQuotientRepresentative b * a.val)
    ∂Measure.pi fun _ => Q.Dy.dx
def InertDualZetaIntegral (n r : ℕ) (W : Q.x.G n → ℂ) (W' : Q.x.G r → ℂ) (s : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.Dx fun a : Q.x.G r => LocalCorrespondence.ev W (Q.ww n r * Q.ul n a.val) * W' a * Q.absDetPow a (s + ((n : ℂ) - r - 1) / 2)
end QL

open QL

def KirillovInjectivityLocal : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (m : ℕ) (σ : LocalCorrespondence.Irr x (m + 1)), σ.Generic →
  ∀ W ∈ σ.Wh D.ψ, (∀ h : x.G m, LocalCorrespondence.ev W (QL.d1 h.val) = 0) → W = 0
def KirillovInjectivity : Prop := KirillovInjectivityLocal

def InertWhittakerPointwiseFormula : Prop := ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 →
  ∀ (Q : QL G) (a : LocalCorrespondence.ArtinMapFamily) (εf : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec) (lam : ℂ),
    LocalCorrespondence.IsLocalLanglandsData a εf rr → Q.Lam εf lam → IsCompactMeasureNormalized Q.Dx → IsCompactMeasureNormalized Q.Dy → ∃ (c : Fin 3 → kˣ) (j : ℤ),
    ∀ (ω ωP : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ), Q.Test ω Φ →
    ∀ (g : Q.x.G (r' + 1)) (s : ℂ),
      ((‖g.val.det‖ : ℝ) : ℂ) ^ (((m + 1 : ℂ) - (r' + 1) - 1) / 2) * LocalCorrespondence.ev (Q.InertWhittakerOfTestFunction Φ) (Q.ww (m + 1) (r' + 1) * Q.ul (m + 1) g.val) =
        Q.inertProportionalityFactor c j lam ωP s * ∫ b : Tri (r' + 1) → Q.y.K,
          LocalCorrespondence.hat Q.Dy (Q.InertPartialOrbitalIntegral (m + 1) (r' + 1) Φ (Q.unipotentQuotientRepresentative b * g.val)) (Q.eFirst (r' + 1)) *
            conj (Q.inertBaseUnipotentCharacter b) ∂Measure.pi fun _ => Q.Dy.dx

def X2 : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], InertWhittakerPointwiseFormula (F := F) (k := k)
end ArtinGalois.EllipticWhittakerLocal
