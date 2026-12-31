import AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.Base
import AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.CanonicalBasis
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GroupRingFunctions

namespace PadicSections
namespace G
namespace LabelledCurveModuli
open B HR
noncomputable section
variable {p : ℕ} {K : Type} [Field K] (Β : BadPlacesBaseData p K) {ι : Type} (y : ValuationSubring K → ι → kF (K := K) p)
def evY (b : ℕ) (v : ValuationSubring K) (s : kF (K := K) p ≃+* kF (K := K) p) : MvPolynomial (Option ι) ℤ →+* kF (K := K) p :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) fun o => o.elim (Β.ze b) fun i => s (y v i)
open Classical in
def Aff (l b e M : ℕ) (Ps : Finset (MvPolynomial (Fin M) (MvPolynomial (Option ι) ℤ)))
    (G : MvPolynomial (Fin M) (MvPolynomial (Option ι) ℤ)) : Prop :=
  Β.IsLocallyConstantInFrobenius l b (fun v s a => ({t : Fin M → kF (K := K) p | (∀ i, t i ^ p ^ (Β.dg v * a) = t i) ∧
    (∀ P ∈ Ps, P.eval₂ (evY Β y b v s) t = 0) ∧ G.eval₂ (evY Β y b v s) t ≠ 0}.ncard : ℤ)) ∧
  Β.IsArtinDeterminantQuotient l b fun v s a z => ∃ fr : Equiv.Perm (Fin M → kF (K := K) p), (∀ t i, fr t i = t i ^ p ^ (Β.dg v * a)) ∧
    z = weightedOrbitZeta fr fun t => if ∀ P ∈ Ps, P.eval₂ (evY Β y b v s) t = 0 then
      G.eval₂ (evY Β y b v s) t ^ ((p ^ (Β.dg v * a) - 1) / e) else 0
def Rat : Prop := ∀ v ∉ Β.S₀, ∀ i, y v i ^ p ^ Β.dg v = y v i
end
end LabelledCurveModuli
end G
end PadicSections
