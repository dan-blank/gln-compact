import AbelianVarieties.PadicPeriodBound.JetGap.Ground

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem
namespace Lq

variable {L G : Type} [Field L] [NumberField L] {n : ℕ} (r : Res L n)
variable [Fintype G] [DecidableEq G] {r} {f f' : En G r.O} {t t' : Matrix (G × B L) (G × B L) ℤ}
def zM {G' : Type} (θ : Matrix G' G (𝓞 L)) : Matrix (G' × B L) (G × B L) ℤ :=
  fun p q => (RingOfIntegers.basis L).repr (θ p.1 q.1 * RingOfIntegers.basis L q.2) p.2
omit [Fintype G] [DecidableEq G] in
theorem cast_integralMatrix_eq_rationalMatrix {G' : Type} (θ : Matrix G' G (𝓞 L)) : intCastMatrix₂ ℚ (zM θ) = ratM (θ.map (algebraMap _ L)) := by
  ext p q
  rw [ratM, map_apply, integralBasis_apply, ← map_mul, integralBasis_repr_apply]; rfl
variable {A : Arith} {q : Nat.Primes} {d : ℕ} [Nonempty G] {dc : DecidableEq (G × B L)} (w : Wn A q d (G × B L))
  {r : Res L (q.1 ^ d)} {f f' : En G r.O}
end Lq

end PeriodBoundJetGap
