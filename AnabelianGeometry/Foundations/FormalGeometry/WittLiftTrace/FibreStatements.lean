import Mathlib
import AnabelianGeometry.Foundations.FormalGeometry.WittLiftTrace.WittVectorInclusion

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfTrT

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

def tQ (om : TeichmullerMapData k p) (Q : ℕ) (x : AlgebraicClosure k) : ConstructionWittRing om Q :=
  if h : om.om x ∈ TeichmullerWittSubring k om Q then ⟨_, h⟩ else 0

def mu (om : TeichmullerMapData k p) (q n κ : ℕ) : Finset (WittLevelRing om (q ^ (2 * n)) κ) :=
  (nthRoots (q ^ n - 1) (1 : AlgebraicClosure k)).toFinset.image
    (fun x => Ideal.Quotient.mk _ (tQ om (q ^ (2 * n)) x))

def bw {om : TeichmullerMapData k p} {q : ℕ} [NeZero q] {Fs : Finset k} {Fb : Polynomial (Polynomial k)}
    {I : Type} [Fintype I] (hP : I → MvPolynomial (Fin 3) k) (hf : Facts om q Fs Fb) (κ : ℕ)
    (w : List (I → Fin q)) : LevelAdjoinRootRing om q κ Fs Fb :=
  ∏ i, (GeoOf om hP hf).H κ i ^ ModelConstruction.xw w i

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
