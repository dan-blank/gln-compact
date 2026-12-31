import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.Statement

noncomputable section

namespace PadicSections
namespace G

open HE

def degreeModHom {G : Type} [Group G] [TopologicalSpace G] (deg : G → ProfiniteInteger) (hd : IsProfiniteDegree deg)
    (n : ℕ+) : G →* Multiplicative (ZMod n) where
  toFun g := Multiplicative.ofAdd ((deg g).1 n)
  map_one' := by
    have h := (hd n).1 1 1
    simp only [mul_one] at h
    have : (deg 1).1 n = 0 := by
      have h2 : (deg 1).1 n + (deg 1).1 n = (deg 1).1 n + 0 := by rw [add_zero]; exact h.symm
      exact add_left_cancel h2
    rw [this]; rfl
  map_mul' g h := by
    rw [(hd n).1 g h]; rfl

def degreeHomFamily {G : Type} [Group G] [TopologicalSpace G] (deg : G → ProfiniteInteger) (hd : IsProfiniteDegree deg) :
    ∀ n : ℕ, G →* Multiplicative (ZMod n)
  | 0 => 1
  | (k + 1) => degreeModHom deg hd k.succPNat

instance absoluteGalois_t2Space (E : Type) [Field E] : T2Space (GK E) := inferInstance
instance totallyDisconnectedSpace_GK (E : Type) [Field E] : TotallyDisconnectedSpace (GK E) := inferInstance

end G
end PadicSections

end
