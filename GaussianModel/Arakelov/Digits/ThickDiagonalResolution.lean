import GaussianModel.Arakelov.Digits.VanishingSections
import GaussianModel.Ramanujan.Variety.Smooth.RegularLocalRings
import GaussianModel.Ramanujan.Variety.Koszul.StableAnnihilator.Main
import Mathlib.RingTheory.RegularLocalRing.Polynomial

noncomputable section
namespace Arakelov.Digit
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety TensorProduct
open MvPowerSeries (C monomial)
variable {k I R : Type} [CommRing k] [CommRing R] {d N : ℕ} {X : Variety k} {u : I → ℕ}

namespace Setup
variable [e : Standard X] [base : Base X d] (S : Setup d X)

@[implicit_reducible] def square : Atlas (X.prod X) (box S.x S.x).deg where
  ι := S.𝒜.ι × S.𝒜.ι
  order := inferInstanceAs (LinearOrder (S.𝒜.ι ×ₗ S.𝒜.ι))
  chart ω := (S.𝒜.chart ω.1).prod (S.𝒜.chart ω.2)
  cover z := have ⟨α, a⟩ := S.𝒜.cover ((X.fst X).pt z); have ⟨β, b⟩ := S.𝒜.cover ((X.snd X).pt z)
    ⟨(α, β), by
      convert z.isPrime.mul_notMem (mt ((X.fst X).mem_pt (S.𝒜.s α).mem).2 a) (mt ((X.snd X).mem_pt (S.𝒜.s β).mem).2 b)
      exact .symm ((Algebra.TensorProduct.tmul_mul_tmul ..).trans (by simp))⟩

variable (ω : S.square.ι)

def inl : S.R ω.1 →+* S.square.R ω := algebraMap _ (S.R ω.1 ⊗[k] S.R ω.2)
def inr : S.R ω.2 →+* S.square.R ω := (Algebra.TensorProduct.includeRight (A := S.R ω.1)).toRingHom

@[simp] theorem π_left (a) : S.square.π ω (left a) = S.inl ω (S.π ω.1 a) := congrArg (S.π ω.1 a ⊗ₜ[k] ·) (map_one (S.π ω.2))
@[simp] theorem π_right (a) : S.square.π ω (right a) = S.inr ω (S.π ω.2 a) := congrArg (· ⊗ₜ[k] S.π ω.2 a) (map_one (S.π ω.1))

theorem exists_shift : ∃ T : Shift (S.square.R ω) d, (∀ r, T.θ (S.inl ω r) = ((S.T ω.1).θ r).map (S.inl ω)) ∧ ∀ r, T.θ (S.inr ω r) = C (S.inr ω r) :=
  ((S.T ω.1).exists_tensor (R' := S.R ω.2) (S.T ω.1).linear).imp fun _ h => ⟨fun r => (h r 1).trans (mul_one _), fun r => (h 1 r).trans (by simp; rfl)⟩

end Setup
end Arakelov.Digit
