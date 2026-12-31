import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Defs
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Degrees.ConstantFactor
import GaussianModel.SteinbergRankThree.Surface.Polarisation.FiniteDegree
import GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.HardSubspaceWidth.CostMonotonicity

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {X Y N A N' A' C : Ω.Sub Unit} {ξ : V.Cl} {u v m : ℝ}

variable (V) in
def sheaves : Class Ω := V.const.toClass.adjoin fun Y : {Y // V.Finite (sys ⊤ Y)} => Y.1

omit [Complete Ω] in
theorem sheaves_le : V.sheaves ≤ V.field.toClass := Class.adjoin_le.2 ⟨fun _ _ _ c => V.le c, fun Y => (Sys.over_sys.1 Y.2.over).2.1⟩

theorem sheaf_iff : V.Sheaf Y ↔ V.sheaves Y := by
  refine ⟨fun y => ?_, fun y => ⟨sheaves_le y, fun z => .of_adjoin (N := fun _ => ⊤) Subtype.prop (fun _ => le_top) y V.const.top ?_⟩⟩
  · obtain rfl | z := eq_or_ne Y ⊤
    exacts [Class.top _, Class.adjoin_self _ (fun Y : {Y // V.Finite (sys ⊤ Y)} => Y.1) ⟨Y, y.finite z⟩]
  exact (exc_nonneg ..).lt_of_ne' fun e => z (top_unique (excess_eq_zero₂.1 e))

theorem Sheaf.const (c : V.const C) : V.Sheaf C := sheaf_iff.2 (Class.le_adjoin _ _ c)
theorem Sheaf.inf (x : V.Sheaf X) (y : V.Sheaf Y) : V.Sheaf (X ⊓ Y) := sheaf_iff.2 (Class.inf _ (sheaf_iff.1 x) (sheaf_iff.1 y))
theorem Sheaf.sup (x : V.Sheaf X) (y : V.Sheaf Y) : V.Sheaf (X ⊔ Y) := sheaf_iff.2 (Class.sup _ (sheaf_iff.1 x) (sheaf_iff.1 y))

@[simp] theorem poles_perm (g) (X : Ω.Sub Unit) : V.poles (perm g X) = V.poles X := by rw [poles, poles, ← sys_perm g ⊤ X, Lax.map_top]

end SteinbergRankThree.Hodge.Variety
