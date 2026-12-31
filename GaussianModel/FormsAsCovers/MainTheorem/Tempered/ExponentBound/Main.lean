import GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.RiemannHypothesisFactors
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.QuadraticTowers

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Tempered

open NumberField Module ComplexConjugate Filter Finset Quarter
open GaussianFoundations.Ideles (Place)
open GaussianTensorProducts (place)
open GaussianTensorProducts.Zeros (algebra)
open Infinity.Capelli (envelope Takes)
open scoped Classical

variable {E : Type} [Field E] [NumberField E] {A : Invariants}

variable (E) in
def Cusp.one : Cusp E := ⟨1, one_pos, 1, ∅, 1, ⟨one_ne_zero, continuous_const, ⟨1, by simp⟩, fun _ _ => rfl, fun _ _ _ _ _ => by omega⟩, fun v _ =>
  ⟨fun _ _ _ => rfl, fun ϖ _ j a b g => by
    obtain rfl := a.antisymm b
    rw [Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self (M := RamanujanBound.Statement.maximalCompact 1 v) _, ?_⟩]
    · simp
    rintro _ ⟨k, rfl⟩
    exact (congrArg _ (Units.ext (Matrix.ext fun i j => by simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm]))).trans
      (QuotientGroup.mk_mul_of_mem _ k.2)⟩⟩

end FormsAsCovers.Summit.Tempered
