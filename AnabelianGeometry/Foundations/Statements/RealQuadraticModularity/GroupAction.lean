import Mathlib


noncomputable section

namespace PadicSections
namespace G
namespace LatticeNeighbourCongruence

open Classical Finset

section

variable {G X V : Type} [Group G] [MulAction G X] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (f : X → V)

def fg (g : G) (L : X) : V := ρ g⁻¹ (f (g • L))

def TranslateFixingStabilizer (L : X) : Set G := {a | a • L = L ∧ ∀ g : G, ρ a (fg ρ f g L) = fg ρ f g L}

def Tr (nb : X → Finset X) (sc : X → X) (x : ℂ) : Prop :=
  x ≠ 0 ∧ sc.Injective ∧ ∀ L : X,
    (∀ g : G, sc (g • L) = g • sc L ∧ ∀ L' ∈ nb L, g • L' ∈ nb (g • L)) ∧ f (sc L) = f L ∧
    (∀ L' ∈ nb L, sc L ∈ nb L') ∧ ∑ L' ∈ nb L, f L' = x • f L ∧
    {v : V | ∃ a : G, a • L = L ∧ v = ρ a (f L)}.Finite ∧ 3 ≤ #(nb L) ∧
    ∀ A ∈ nb L, ∀ B ∈ nb L, ∀ C ∈ nb L, B ≠ A → C ≠ A → ∃ e ∈ TranslateFixingStabilizer ρ f L, e • A = A ∧ e • B = C

end

end LatticeNeighbourCongruence
end G
end PadicSections
