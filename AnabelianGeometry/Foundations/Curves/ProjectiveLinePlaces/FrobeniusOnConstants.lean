import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroFamily
import AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.FrobeniusOnConstants
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.FrobeniusAndInertia
import AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConstantField
import AnabelianGeometry.Foundations.Curves.ProjectiveLinePlaces.CoefficientTransport

noncomputable section

namespace PadicSections
namespace G
namespace HR
namespace FrobeniusOnClosureConstants

open B

variable {p : ℕ} {K : Type} [Field K]

theorem mem_constantField_iff (hp : p.Prime) (hc : CharP (HE.Cl K) p) {x : HE.Cl K} :
    x ∈ kF (K := K) p ↔ x ∈ HE.kSet (K := K) p :=
  ⟨FrobeniusFixedConstants.mem_kF hp hc, fun h => Subfield.subset_closure h⟩

theorem keep_pow {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} (h : ∀ a, g a ∈ u ↔ a ∈ u) :
    ∀ j : ℕ, ∀ a, (g ^ j) a ∈ u ↔ a ∈ u
  | 0 => fun a => by simp
  | j + 1 => fun a => by rw [pow_succ, AlgEquiv.mul_apply, keep_pow h j, h]

theorem act_eq {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} (h : ∀ a, g a ∈ u ↔ a ∈ u) :
    HE.act g u = u := by
  ext a
  simp only [HE.act, ValuationSubring.mem_comap]
  rw [← h]
  simp

theorem act_one (u : ValuationSubring (HE.Cl K)) : HE.act (1 : HE.GK K) u = u :=
  act_eq (fun a => by simp)

theorem act_mem {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} (a : HE.Cl K) :
    g a ∈ HE.act g u ↔ a ∈ u := by
  simp [HE.act, ValuationSubring.mem_comap]

end FrobeniusOnClosureConstants
end HR
end G
end PadicSections
