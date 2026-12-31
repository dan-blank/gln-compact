import GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.FlatProducts
import GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.ApproximateIsomorphism

namespace RankTwoForms.Hybrid.Multi
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
variable {A B B' : Multi} {n : ℕ} {ι α : Type} [Finite ι] [Finite α] {R : Set Site} {ε : ℝ}

namespace Hom
variable (f : A.Hom B) (f' : A.Hom B')

theorem fieldOver_eq (n : ℕ) : MultiSurfaceFunctions.fieldOver (A.field n) f.emb = B.field n := by
  have c ⦃ι : Type⦄ [Finite ι] (X : B.k.Sub ι) := MultiSurfaceFunctions.fieldOver_const (F := A.field n) (f := f.emb) X
  refine le_antisymm (MultiSurfaceFunctions.fieldOver_le (fun _ _ => field_const) (field_le (F := (B.field n).preimage (MultiSurfaceFunctions.map n f.emb)) (fun _ _ X => ?_) fun j _ _ Y y => ?_))
    (field_le c fun j => (f.change j).field_eq.trans_le ((A.S j).fieldOver_le (F := (MultiSurfaceFunctions.fieldOver (A.field n) f.emb).preimage (Fun.value B.k j))
      (fun _ _ X => ?_) fun _ _ Y y => ?_)) <;> rw [SubField.preimage_apply]
  · rw [MultiSurfaceFunctions.map_const]; exact field_const _
  · rw [MultiSurfaceFunctions.map_value]; exact field_value ((f.change j).field_eq.ge (Surf.fieldOver_map y))
  · rw [Fun.value_const]; exact c X
  · rw [← MultiSurfaceFunctions.map_value]; exact MultiSurfaceFunctions.fieldOver_map (field_value y)

end Hom

variable (A) {y : (Fin n → ℕ) → A.k.Sub ι}

end RankTwoForms.Hybrid.Multi
