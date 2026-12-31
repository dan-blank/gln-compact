import Mathlib
import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

noncomputable section

namespace PadicSections
namespace G
namespace HasNonzeroRiemannRochSpace

open scoped BigOperators

def wt {d : ℕ} (i : Fin d) : ℕ := if i.1 < 2 then 1 else 2

def D {F : Type} [Group F] {d : ℕ} (x : Fin d → F) {M : Type} [AddCommGroup M]
    (i : Fin d) (ph : F → M) : F → M := fun g => ph (x i * g) - ph g

def IteratedWordDifference {F : Type} [Group F] {d : ℕ} (x : Fin d → F) {M : Type} [AddCommGroup M] :
    List (Fin d) → (F → M) → F → M
  | [], ph => ph
  | i :: w, ph => IteratedWordDifference x w (D x i ph)

def ev {F : Type} [Group F] {d : ℕ} (x : Fin d → F) {M : Type} [AddCommGroup M]
    (w : List (Fin d)) (ph : F → M) : M := IteratedWordDifference x w ph 1

def R (l : ℕ) [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F] {d : ℕ}
    (x : Fin d → F) (fi : List (Fin d) → F → ℤ_[l]) (de : F ≃ₜ* F)
    (w w' : List (Fin d)) : ℤ_[l] :=
  ev x w' (fun g => fi w (de g))

end HasNonzeroRiemannRochSpace
end G
end PadicSections
