import GaussianModel.Foundations.Statement.Curves
import GaussianModel.Foundations.Orbits.Main
import GaussianModel.Foundations.CodesAndCurves.CodesAnyClasses
import GaussianModel.Foundations.RiemannRoch.Main
import GaussianModel.Foundations.Limit.Main
import GaussianModel.Foundations.Places.Main
import GaussianModel.Foundations.Sheaves.Main

namespace GaussianFoundations
open Filter Probe RiemannRochFamily Statement
variable {Z : Flow} {π : Primes Z} {L : Lin} [World L]

theorem Sections.rest [Sheaves L] {C : Constants L} {A : Z → L.Sub Unit} (σ : Sections C A) : RiemannRochSectionProperties σ :=
  ⟨fun _ _ _ => σ.Γ_tens, fun f _ _ _ _ => σ.generation_le f, fun f _ _ _ => σ.exc_weightedSections_map_le_H1 f⟩

namespace Curve
open Sheaf Places MeasureTheory
variable [Sheaves L] [Places L] [RegularDivisors L] (c : Curve L Z) [MovingDivisors c] [Graphs c]

theorem isBump_bump [GraphBoxes c] [GraphHeights c] {t} (l : c.S.t₁ < t) (l' : t < c.S.γ) : c.IsBump (c.S.bump t) := by
  refine ⟨c.S.isProfile_bump l, c.S.continuous_bump l, c.S.integral_bump_pos l l', ?_, 450 * c.S.C₀ ^ 2,
    fun h p z k => by simpa using GraphHeights.out (c := c) (k := k) z l l' p k.cast_nonneg le_rfl⟩
  conv_lhs => rw [← GraphBoxes.adj_bump l]
  simp [Flow.adj, (Z.exp_pos _).ne', integral_inv_eq_self]

end Curve

end GaussianFoundations
