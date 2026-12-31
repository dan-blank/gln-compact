import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace RankAndEquidistribution

open Finset Filter Topology Polynomial

def E2 : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (B : Matrix (Fin n) (Fin n) F) (rh : ℕ),
    (∀ i, 1 ≤ i → (B ^ i).rank = rh) →
    ∃ g : F[X], B.charpoly = X ^ (n - rh) * g ∧ g.eval 0 ≠ 0

def D5 : Prop :=
  ∀ la : (n : ℕ) → ZMod n,
    (∀ m n (h : m ∣ n), ZMod.castHom h (ZMod m) (la n) = la m) →
    (∀ c : ℤ, ∃ n, la n ≠ (c : ZMod n)) →
    ∀ B : ℕ, ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i → ∀ c : ℤ, |c| ≤ B → la i.factorial ≠ (c : ZMod i.factorial)

end RankAndEquidistribution
end G
end PadicSections
