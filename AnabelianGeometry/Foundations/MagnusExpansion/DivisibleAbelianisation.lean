import AnabelianGeometry.Foundations.MagnusExpansion.LinearCharacter

namespace PadicSections
namespace MagnusFiltration

open SurfaceWeightFiltration SurfaceWordRingMaps SurfaceMagnusMaps LinearLetterCharacter

namespace DivisibleAbelianizationStep

theorem hNk (p g w n k : ℕ) [Fact p.Prime] (hn : n ≤ k + w) (i : SL g) :
    ((p ^ k : ℕ) : ℤ) • SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) = 0 := by
  have h := mono_mem p w n k [i]
  have e : SurfaceWordRing.mk p g w n ((p : FreeAlgebra ℤ (SL g)) ^ k * freeAlgebraWord [i]) =
      ((p ^ k : ℕ) : ℤ) • SurfaceWordRing.mk p g w n (FreeAlgebra.ι ℤ i) := by
    rw [zsmul_eq_mul, map_mul, map_pow, map_natCast]; simp [freeAlgebraWord]
  rw [← e]
  exact eq_zero (by simp only [List.length_singleton, mul_one]; omega) h

end DivisibleAbelianizationStep

end MagnusFiltration
end PadicSections
