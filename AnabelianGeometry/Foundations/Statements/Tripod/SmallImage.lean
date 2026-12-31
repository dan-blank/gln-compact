import AnabelianGeometry.Foundations.Statements.KummerTheory.LocalCharacters
import AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.Statement
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums StableImageTrace

variable {K : Type} [Field K] (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p]
abbrev G2 : Type := Matrix.GeneralLinearGroup (Fin 2) (EllAdicAlgClosure l)
def DigitBinomialProduct (f A C : ℕ) : Polynomial (ZMod p) := ∏ i ∈ Finset.range f, BinomialProductPolynomial p (A / p ^ i % p) (C / p ^ i % p) ^ p ^ i
def ZerosHavePrimePowerOrder (Y : Cv K) (y : HE.Cl K) : Prop := ∀ w : ValuationSubring (HE.Cl K), w.valuation y < 1 → ∃ t e, IsUniformiserOfSubfield Y.F.toSubfield w t ∧ w.valuation y = w.valuation t ^ l ^ (e : ℕ)
def ForallTeichmullerPlaceData (P : ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (_ : 𝒪 →+* kF (K := K) p)
    (_ : kF (K := K) p →*₀ EllAdicAlgClosure l), Prop) : Prop := ForallGlobalFunctionField fun p l _ _ K _ _ => ∀ (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l), IsLocalHom r₀ →
  (∀ c, ∃ x : 𝒪, (x : EllAdicAlgClosure l) = θ c ∧ r₀ x = c) → P p l K 𝒪 r₀ θ
open Classical in
def tr {X : Cv K} (W : X.G →* G2 l) (g : HE.GK K) : EllAdicAlgClosure l := if h : g ∈ X.G then (W ⟨g, h⟩).val.trace else 0
open Classical in
def dt {X : Cv K} (W : X.G →* G2 l) (g : HE.GK K) : EllAdicAlgClosure l := if h : g ∈ X.G then (W ⟨g, h⟩).val.det else 0
def IsNormUpToTorsion (Y : Cv K) (d : HE.GK K → EllAdicAlgClosure l) : Prop := ∃ m : ℕ, 1 ≤ m ∧ ∀ g ∈ Y.G, ∀ n : ℕ, (∀ c ∈ HE.kSet (K := K) p, g c = c ^ p ^ n) → d g ^ m = (p : EllAdicAlgClosure l) ^ (n * m)
def R3 : Prop := ForallTeichmullerPlaceData fun p l _ _ K _ _ 𝒪 r₀ _ => ∀ (Y : Cv K) a (ρ : Y.G →* G2 l) a' α, Y.IsAdmissibleCurve p a → Rp p l Y ρ → IsNormUpToTorsion p l Y (dt l ρ) → IsUnitRootKummerElement p l 𝒪 r₀ Y a' (tr l ρ) α →
  (∃ g ∈ Y.G, ∃ w n, HE.Fr p g w n ∧ 𝒪.valuation (tr l ρ g) < 1) → ∀ U : Subgroup Y.G, IsOpen (U : Set Y.G) → ∀ v : Fin 2 → EllAdicAlgClosure l, v ≠ 0 →
    ∃ g ∈ U, g.1 ∈ HE.barPart (K := K) p ⊤ ∧ ∀ c : EllAdicAlgClosure l, (ρ g).val.mulVec v ≠ c • v
variable (𝒪 : ValuationSubring (EllAdicAlgClosure l)) (r₀ : 𝒪 →+* kF (K := K) p) (θ : kF (K := K) p →*₀ EllAdicAlgClosure l) {s : ℕ}
def hs {R : Type} [CommRing R] (t d : R) : ℕ → R
  | 0 => 1
  | 1 => t
  | k + 2 => t * hs t d (k + 1) - d * hs t d k
def od (X : Cv K) (t : Fin s → HE.GK K → EllAdicAlgClosure l) : Cv K :=
  ⟨X.F, X.S ∪ {v | ∃ i w g n, w.comap (algebraMap X.F (HE.Cl K)) = v ∧ g ∈ X.G ∧ HE.Fr p g w n ∧ 𝒪.valuation (t i g) ≠ 1}⟩
def IsWittValueOver (E : Polynomial ℤ) {A : FrobeniusPsiRing} (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K)) (y : HE.Cl K) (x : A.Γ) (z : kF (K := K) p) (v : RamifiedWittVector p E (kF (K := K) p)) : Prop :=
  ∃ (w : ValuationSubring (HE.Cl K)) (rs : w →+* kF (K := K) p) (xw : RamifiedWittVector p E w), w.valuation (y - (z : HE.Cl K)) < 1 ∧
    (∀ c : w, w.valuation ((c : HE.Cl K) - (rs c : HE.Cl K)) < 1) ∧ wm p E w.subtype xw = ι x ∧ wm p E rs xw = v
def Mx (E : Polynomial ℤ) (a : ℕ) {A : FrobeniusPsiRing} (ι : A.Γ →+* RamifiedWittVector p E (HE.Cl K)) (y : HE.Cl K) (Y : Finset (kF (K := K) p)) (C r s : ℕ)
    (σ : ℕ → RamifiedWittVector p E (kF (K := K) p)) : Prop := ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (wt : J → ℕ) (B : Matrix J J A.Γ)
  (Bz : kF (K := K) p → Matrix J J (RamifiedWittVector p E (kF (K := K) p))), (∀ t, {j | wt j ≤ t}.ncard ≤ r * (t + 1) ^ s) ∧ (∀ j j', IsOverconvergentRational p E a ι y Y C (B j j') ∧
    A.π ^ wt j' ∣ B j j' ∧ ∀ z, z ≠ 0 → z ∉ Y → IsWittValueOver p E ι y (B j j') z (Bz z j j')) ∧ ∀ n, 1 ≤ n →
    σ n = ∑ᶠ z ∈ {z : kF (K := K) p | z ^ (p ^ (a * n) - 1) = 1 ∧ z ∉ Y}, (((List.range n).map fun i => (Bz z).map (fr p E _ (a * i))).prod).trace
end AffineCurveCorrespondences
end G
end PadicSections
