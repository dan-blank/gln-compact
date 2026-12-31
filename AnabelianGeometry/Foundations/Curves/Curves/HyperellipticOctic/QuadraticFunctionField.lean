import AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {Om : Type u} [Field Om]

def HyperellipticDefiningPoly (f : Om[X]) : (RatFunc Om)[X] := X ^ 2 - C (algebraMap Om[X] (RatFunc Om) f)

theorem ratFunc_sq_ne_of_squarefree {f : Om[X]} (hf : Squarefree f) (hd : 0 < f.natDegree) (q : RatFunc Om) :
    q ^ 2 ≠ algebraMap Om[X] (RatFunc Om) f := by
  intro hq
  have hi : IsIntegral Om[X] (q ^ 2) := by rw [hq]; exact isIntegral_algebraMap
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := Om[X])
    (K := RatFunc Om) two_pos hi
  have h2 : r ^ 2 = f := by
    apply IsFractionRing.injective Om[X] (RatFunc Om)
    rw [map_pow, hr, hq]
  have hu : IsUnit r := hf r ⟨1, by rw [mul_one, ← sq, h2]⟩
  have : f.natDegree = 0 := by rw [← h2]; exact natDegree_eq_zero_of_isUnit (hu.pow 2)
  omega

variable (f : Om[X]) [Fact (Irreducible (HyperellipticDefiningPoly f))]

end K
end PadicSections

end
