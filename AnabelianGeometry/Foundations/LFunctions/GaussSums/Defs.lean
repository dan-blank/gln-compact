import AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace LevelLFunctionRoots

class Lvl where
  Zs : ∀ (K : Type) [Field K], Set (ValuationSubring K)
  H : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K], Finset (B.HPlace ka K) → (Ide ka K →* (PadicAlgCl l)ˣ) → Prop
  fz : ∀ {ka K : Type} [Field ka] [Field K] [Algebra ka K], Finset (B.HPlace ka K) → B.HDiv ka K
  gs : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K], AddChar ka (PadicAlgCl l) → ((B.HPlace ka K → K) →ₗ[ka] ka) →
    (B.HPlace ka K → Kˣ) → B.HDiv ka K → (Ide ka K →* (PadicAlgCl l)ˣ) → Finset (B.HPlace ka K) → PadicAlgCl l
  sub : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), H M ch → ∀ v ∈ Zs K, ∃ x ∈ M, x.1 = v
  three : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), H M ch → 3 ≤ M.card
  cond : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), H M ch → H (HeckeConductorPlaces M ch) ch
  inv : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), H M ch → H M ch⁻¹
  pow : ∀ {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), H M ch → ∀ k : ℕ, H M (ch ^ l ^ k)

variable [Lvl]

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def IsHecke {l : ℕ} [Fact l.Prime] (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) : Prop :=
  (∃ n : ℕ, 0 < n ∧ ∀ x, ch x ^ n = 1) ∧ Lvl.H M ch

def fD (f : Finset (B.HPlace ka K)) : B.HDiv ka K := Lvl.fz f

def LevelGaussSum {l : ℕ} [Fact l.Prime] (ψ : AddChar ka (PadicAlgCl l)) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (pi : B.HPlace ka K → Kˣ) (K0 : B.HDiv ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ)
    (f : Finset (B.HPlace ka K)) : PadicAlgCl l := Lvl.gs ψ om pi K0 ch f

def SatisfiesFunctionalEquation {l : ℕ} [Fact l.Prime] (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ) (x0 : B.HPlace ka K)
    (la : B.HDiv ka K → PadicAlgCl l) : Prop :=
  ∀ (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), x0 ∉ M → IsHecke M ch →
    TrivAt x0 ch → ∀ j : ℤ,
      LevelGaussSum ψ om pi K0 ch (HeckeConductorPlaces M ch) * (Nat.card ka : PadicAlgCl l) ^ (-j) *
                     cf pi la ch (HeckeConductorPlaces M ch) j =
        LevelGaussSum ψ om pi K0 ch⁻¹ (HeckeConductorPlaces M ch) *
                       (Nat.card ka : PadicAlgCl l) ^ (-(2 * (2 * g - 2 + (fD (HeckeConductorPlaces M ch)).deg) - j)) *
          cf pi la ch⁻¹ (HeckeConductorPlaces M ch) (2 * (2 * g - 2 + (fD (HeckeConductorPlaces M ch)).deg) - j)

end LevelLFunctionRoots
end FunctionFieldLFunctionRoots
end G
end PadicSections
