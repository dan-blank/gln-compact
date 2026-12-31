import Mathlib

universe u

namespace PadicSections

structure IsProP (p : ℕ) (F : Type u) [Group F] [TopologicalSpace F] : Prop where
  grp : IsTopologicalGroup F
  compact : CompactSpace F
  t2 : T2Space F
  td : TotallyDisconnectedSpace F
  pgroup : ∀ (U : Subgroup F) [U.Normal], IsOpen (U : Set F) → IsPGroup p (F ⧸ U)

end PadicSections
