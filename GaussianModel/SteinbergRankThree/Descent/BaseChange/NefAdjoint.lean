import GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.Embeddings
import GaussianModel.SteinbergRankThree.HodgeIndex.RiemannTheorem.ExactRoofExistence

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
open scoped RealInnerProductSpace

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {V : Variety Ω} {V' : Variety Ω'} {X Z : Sys Ω} {a ξ : V.Cl}

theorem exists_dual : ∃ d : (V.Cl →L[ℝ] ℝ) →L[ℝ] V.Cl, ∀ f a, d f ⬝ a = f a := by
  let r : V.Cl →L[ℝ] V.Cl := (2 : ℝ) • (innerSL ℝ (axis : V.Cl)).smulRight axis - .id ℝ _
  have (b a : V.Cl) : r b ⬝ a = ⟪b, a⟫ := by simp [r, axis_dot, dot_eq b, mul_assoc]
  exact ⟨r.comp (InnerProductSpace.toDual ℝ V.Cl).symm.toContinuousLinearEquiv.toContinuousLinearMap,
    fun f a => (this ..).trans InnerProductSpace.toDual_symm_apply⟩

namespace Hom

variable (φ : Hom V V')

theorem exists_adjoint : ∃ p : V'.Cl →L[ℝ] V.Cl, ∀ y a, p y ⬝ a = y ⬝ φ.cl a :=
  have ⟨d, e⟩ := V.exists_dual
  ⟨d.comp (form.flip.comp φ.cl).flip, fun _ _ => e ..⟩

end Hom
end SteinbergRankThree.Hodge.Variety
