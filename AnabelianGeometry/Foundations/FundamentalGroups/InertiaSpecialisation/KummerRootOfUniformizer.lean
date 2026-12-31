import Mathlib
import AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic
import AnabelianGeometry.Foundations.FundamentalGroups.Specialisation.Datum
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.StabilizerIsInertia
import AnabelianGeometry.Foundations.Curves.MobiusCoordinate.Frobenius

noncomputable section

namespace PadicSections
namespace G
namespace CanonicalGeneratorKummerRoot

open B

variable {k : Type} [Field k] [IsAlgClosed k] {l : ℕ} {S : Set (HPlace k (RatFunc k))}

local notation "E" => twT k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S

theorem const_val (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l S) (c : k) (hc : c ≠ 0) :
    W.1.valuation (algebraMap (RatFunc k) E (algebraMap k (RatFunc k) c)) = 1 := by
  have h1 := (W.1.valuation_le_one_iff _).2 (W.2.2 c)
  have h2 := (W.1.valuation_le_one_iff _).2 (W.2.2 c⁻¹)
  have hm : W.1.valuation (algebraMap (RatFunc k) E (algebraMap k (RatFunc k) c)) *
      W.1.valuation (algebraMap (RatFunc k) E (algebraMap k (RatFunc k) c⁻¹)) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one, map_one]
  by_contra hne
  have hlt := lt_of_le_of_ne h1 hne
  have : W.1.valuation (algebraMap (RatFunc k) E (algebraMap k (RatFunc k) c)) *
      W.1.valuation (algebraMap (RatFunc k) E (algebraMap k (RatFunc k) c⁻¹)) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [hm] at this
  exact lt_irrefl _ this

end CanonicalGeneratorKummerRoot

end G
end PadicSections
