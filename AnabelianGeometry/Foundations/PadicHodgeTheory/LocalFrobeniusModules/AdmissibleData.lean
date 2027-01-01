import Mathlib
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.CyclicTuples
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.Multipliers
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.HeightsAndLattices

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ) (ρ₀ : ℚ) (f : ℕ) [NeZero f] (R : ValuedFrobeniusRingDatum p P) (β : CyclicWittTuple p f P) (Y : CyclicFrameData p f (P := P))

def Lc {O W : Type} [CommRing O] [Algebra O R.B] (D : D6 O R.B W) (U : UntiltData p R) (z : P) : Prop :=
  ∃ la : P, la ≠ 0 ∧ ∀ (n : ℕ) (x : P), x = 1 ∨ x ^ p ^ n = z → ∃ s, D.p ^ (n + D.C) • s ∈ D.Λ n ∧
    U.w (U.sh (la * x)) + ((U.ρ / 2 : ℚ) : WithTop ℚ) ≤ U.w (U.θ s - U.sh (la * x))

end Loc
end G
end PadicSections
