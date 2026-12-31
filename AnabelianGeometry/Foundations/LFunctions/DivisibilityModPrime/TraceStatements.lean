import Mathlib
import AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.KummerCoverData

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

def CharacterProjectionTrace : Prop :=
  ∀ (R : Type) [Field R] (V : Type) [AddCommGroup V] [Module R V] [FiniteDimensional R V]
    (G : Type) [Group G] [Fintype G] (ρ : G →* Module.End R V) (ch : G →* Rˣ),
    (Fintype.card G : R) ≠ 0 → ∀ A : Module.End R V, (∀ g, A * ρ g = ρ g * A) →
    ∀ (U : Submodule R V), (U : Set V) = {x | ∀ g, ρ g x = (ch g : R) • x} →
    ∀ hA : ∀ x ∈ U, A x ∈ U,
      ∑ g, (ch g : R) * LinearMap.trace R V (A * ρ g⁻¹) =
        (Fintype.card G : R) * LinearMap.trace R U (A.restrict hA)

def GeometricTraceStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk K : Type) [Field kk] [Finite kk] [CharP kk p] [Field K] [Algebra kk K],
    B.IsFunField kk K → ∀ S : Set (ValuationSubring K), S.Finite → S.Nonempty →
      S ⊆ PlacesOverSubfield (K := K) kk → ∀ (om : TeichmullerMapData kk p) (n : ℕ), 1 ≤ n →
        ∀ b : K, b ≠ 0 → (∀ v ∈ PlacesOverSubfield (K := K) kk, v ∉ S → v.valuation b = 1) →
          (∃ v ∈ S, ¬ ∃ y : K, v.valuation b = v.valuation y ^ (Nat.card kk ^ n - 1)) →
          ∀ L : (PadicAlgCl p)[X], Belongs (K := K) kk om S (Nat.card kk ^ n) b L →
          ∀ (L1 : Type) [Field L1] [Algebra (AlgebraicClosure kk) L1] (ι : K →+* L1) (y : L1)
            (s : B.ConstantPreservingAut₃ (AlgebraicClosure kk) L1), OneData kk K (Nat.card kk ^ n) b L1 ι y s →
          ∀ hd : B.PlaceDegreeAutInvariant.{0},
          ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ c l₀ : ℕ, ∀ l : ℕ, l.Prime → l₀ ≤ l →
            l ≡ 1 [MOD (Nat.card kk ^ n - 1)] →
            ∀ (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n)) →+* ZMod l),
            ∀ (M : Type) [AddCommGroup M] [Module (ZMod l) M]
              (e : M →+ B.Pic0Tors (AlgebraicClosure kk) L1 l), Function.Injective e →
              Set.range e = Jch hd om io ι y → ∀ T : Module.End (ZMod l) M,
              (∀ x, e (T x) = PhJ hd om io y s (e x)) →
              (∀ x, T x = 0 → x = 0) ∧ Module.Finite (ZMod l) M ∧
              Module.finrank (ZMod l) M ≤ c ∧
              ∃ (W : Type) (_ : AddCommGroup W) (_ : Module (ZMod l) W)
                (_ : Module.Finite (ZMod l) W) (Ps : Module.End (ZMod l) W),
                Module.finrank (ZMod l) W ≤ c ∧ Ps ^ N₀ = 1 ∧
                ∀ m : ℕ, 1 ≤ m → ∃ h : sm (K := K) kk om S (Nat.card kk ^ n) m b ∈
                    Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card kk ^ n)),
                  io ⟨_, h⟩ = -(LinearMap.trace (ZMod l) M (T ^ m) + LinearMap.trace (ZMod l) W (Ps ^ m))

end LFunctionModPrime
end G
end PadicSections
