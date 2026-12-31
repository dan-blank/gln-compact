import Mathlib
import AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.WittVectorInclusion

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfTrT

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

def Base : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p),
    IsAdditiveModMaximalIdeal om → ∀ (q : ℕ) [NeZero q], q = Nat.card k → ∀ (n κ f : ℕ) (Fs : Finset k), 1 ≤ n → 1 ≤ κ →
    q ^ n = p ^ f → (0 : k) ∉ Fs → [NeZero (p ^ f)] →
    ∀ D0 : PsiSemilinearData.Dat (A0k om q κ Fs) q,
    (∀ r, D0.si (algebraMap (WittLevelRing om q κ)[X] (A0 (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (C r)) = algebraMap (WittLevelRing om q κ)[X] (A0 (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (C r)) →
    D0.si (yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) = yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) ^ (q) → D0.y = yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) →
    ∀ D2 : PsiSemilinearData.Dat (A0k om (q ^ (2 * n)) κ Fs) (p ^ f),
    (∀ r, D2.si (algebraMap (WittLevelRing om (q ^ (2 * n)) κ)[X] (A0k om (q ^ (2 * n)) κ Fs) (C r)) = algebraMap (WittLevelRing om (q ^ (2 * n)) κ)[X] (A0k om (q ^ (2 * n)) κ Fs) (C r)) →
    D2.si (yA _ _) = yA _ _ ^ (p ^ f) → D2.y = yA _ _ →
    ∀ (a : A0k om q κ Fs) (N : ℕ) (φ : Module.End (WittLevelRing om q κ) (A0k om q κ Fs)),
    (∀ c, φ c = (PsiSemilinearData.psi D0)^[n] (a * c)) →
    ∀ hφ : ∀ c ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N, φ c ∈ PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N,
    ∃ φ' : Module.End (WittLevelRing om (q ^ (2 * n)) κ) (A0k om (q ^ (2 * n)) κ Fs),
      (∀ c, φ' c = PsiSemilinearData.psi D2 (i0 om q (2 * n) κ Fs a * c)) ∧
    ∃ hφ' : ∀ c ∈ PoleOrderFiltrationStep (WittLevelRing om (q ^ (2 * n)) κ) (TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs) N,
        φ' c ∈ PoleOrderFiltrationStep (WittLevelRing om (q ^ (2 * n)) κ) (TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs) N,
      iR om q (2 * n) κ (LinearMap.trace (WittLevelRing om q κ) (PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N) (φ.restrict hφ)) =
        LinearMap.trace (WittLevelRing om (q ^ (2 * n)) κ) (PoleOrderFiltrationStep (WittLevelRing om (q ^ (2 * n)) κ) (TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs) N)
          (φ'.restrict hφ')

end GeoOfTrT
end G
end PadicSections
