import AnabelianGeometry.Foundations.Curves.InertiaFixedRoots.TameInertiaElement
import AnabelianGeometry.Foundations.Curves.NetOfFunctions.LinearCombination
import AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicLemmas
import AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

theorem natCast_pow_ne_zero_closureConstantField (p : ℕ) [CharP (Cl K) p] {n : ℕ} (hpn : ¬ p ∣ n) {l k : ℕ}
    (hd : l ^ k ∣ n) : ((l ^ k : ℕ) : ClosureConstantField (K := K) p) ≠ 0 := by
  intro h
  have h2 : ((l ^ k : ℕ) : Cl K) = 0 := by
    have := congrArg (algebraMap (ClosureConstantField (K := K) p) (Cl K)) h
    rwa [map_natCast, map_zero] at this
  rw [CharP.cast_eq_zero_iff (Cl K) p] at h2
  exact hpn (h2.trans hd)

end G
end PadicSections

end
