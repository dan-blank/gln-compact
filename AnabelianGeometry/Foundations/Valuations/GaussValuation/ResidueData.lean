import Mathlib

namespace PadicSections.G.HR

structure residueMapData (K L : Type) [Field K] [Field L] where
  S : Subring K
  Φ : K → L
  map_one : Φ 1 = 1
  map_add : ∀ x ∈ S, ∀ y ∈ S, Φ (x + y) = Φ x + Φ y
  map_mul : ∀ x ∈ S, ∀ y ∈ S, Φ (x * y) = Φ x * Φ y
  inv_mem : ∀ x ∈ S, Φ x ≠ 0 → x⁻¹ ∈ S
  val : ∀ x : K, x ∈ S ∨ x⁻¹ ∈ S
  surj : ∀ y : L, ∃ x ∈ S, Φ x = y

end PadicSections.G.HR
