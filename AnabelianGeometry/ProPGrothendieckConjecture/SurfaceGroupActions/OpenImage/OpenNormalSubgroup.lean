import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.UnitAutomorphism
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ConstantsProjection
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.PlaceValues
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.KodairaSpencer.ClassModulo

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open Filter Topology ProPGrothendieck.SurfaceGroupOuterActions ProPGrothendieck.SurfaceGroupOuterActions.C ProPGrothendieck.SurfaceGroupOuterActions.A ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
section
variable {P : Type} [Group P] (I G : Subgroup P) [n : I.Normal]
def tzS : Subgroup P where
  carrier := {x | ∀ g ∈ G, g * x * g⁻¹ * x⁻¹ ∈ I}
  one_mem' g _ := by simp
  mul_mem' {x y} u v g m := by convert mul_mem (u g m) (n.conj_mem _ (v g m) x) using 1; group
  inv_mem' {x} u g m := by convert n.conj_mem _ (inv_mem (u g m)) x⁻¹ using 1; group
variable {I G}
theorem mem_normalizer_of_conj_mem {x : P} (h : ∀ g ∈ G, x * g * x⁻¹ ∈ G ∧ x⁻¹ * g * x ∈ G) : x ∈ Subgroup.normalizer (G : Set P) :=
  fun g => ⟨fun m => (h g m).1, fun m => by simpa [mul_assoc] using (h _ m).2⟩
theorem centralizerModulo_le_normalizer (h : I ≤ G) : tzS I G ≤ Subgroup.normalizer (G : Set P) := fun x u => mem_normalizer_of_conj_mem fun g m =>
  ⟨by convert mul_mem (inv_mem (h (u g m))) m using 1; group, by convert mul_mem (inv_mem (h (inv_mem u g m))) m using 1; group⟩
theorem conj_mem_centralizerModulo_of_mem_normalizer {x y : P} (u : x ∈ tzS I G) (v : y ∈ Subgroup.normalizer (G : Set P)) : y⁻¹ * x * y ∈ tzS I G := fun g m => by
  convert n.conj_mem _ (u _ ((v g).1 m)) y⁻¹ using 1; group
theorem isClosed_normalizer_of_isClosed₃ [TopologicalSpace P] [IsTopologicalGroup P] (h : IsClosed (G : Set P)) : IsClosed (Subgroup.normalizer (G : Set P) : Set P) := by
  have : (Subgroup.normalizer (G : Set P) : Set P) = ⋂ g ∈ G, (fun x => x * g * x⁻¹) ⁻¹' G ∩ (fun x => x⁻¹ * g * x) ⁻¹' G := by
    ext x
    simp only [Set.mem_iInter]
    exact ⟨fun u g m => ⟨(u g).1 m, (Subgroup.mem_normalizer_iff''.1 u g).1 m⟩, mem_normalizer_of_conj_mem⟩
  rw [this]
  exact isClosed_biInter fun g _ => (h.preimage (by fun_prop)).inter (h.preimage (by fun_prop))
theorem infinite_image_of_finite_quotient {C : Type} [Group C] (f : P →* C) (W : Subgroup P) [Finite (P ⧸ W)] (h : Infinite f.range) : (f '' W).Infinite := fun k => by
  refine Set.infinite_coe_iff.1 h (((Set.finite_range fun x : P ⧸ W => f x.out).image2 (· * ·) k).subset ?_)
  rintro _ ⟨x, rfl⟩
  obtain ⟨w, e⟩ := QuotientGroup.mk_out_eq_mul W x
  exact ⟨_, ⟨x, rfl⟩, _, ⟨_, inv_mem w.2, rfl⟩, by simp [e]⟩
end
variable {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p)
abbrev tzP : Type := (meM Y.Q)ˣ × ℤ_[p]ˣ
def innerToProduct : Y.Q →* tzP Y := (MonoidHom.inl _ _).comp innerAutomorphismUnit
def productToMulAut : tzP Y →* MulAut Y.Q := meK.comp (MonoidHom.fst _ _)
variable {Y}
theorem ext_of_productToMulAut_eq_of_snd_eq {x y : tzP Y} (u : productToMulAut Y x = productToMulAut Y y) (v : x.2 = y.2) : x = y :=
  Prod.ext (Units.ext (endomorphism_coe_injective (funext fun q => DFunLike.congr_fun u q))) v
theorem productToMulAut_innerToProduct (q) : productToMulAut Y (innerToProduct Y q) = MulAut.conj q := rfl
theorem innerToProduct_productToMulAut_eq_conj (x q) : innerToProduct Y (productToMulAut Y x q) = x * innerToProduct Y q * x⁻¹ := ext_of_productToMulAut_eq_of_snd_eq (by
  simp only [map_mul, map_inv, productToMulAut_innerToProduct]; ext y; simp) (show 1 = x.2 * 1 * x.2⁻¹ by simp)
instance instNormalRangeInnerToProduct : (innerToProduct Y).range.Normal := ⟨by rintro _ ⟨q, rfl⟩ x; exact ⟨_, innerToProduct_productToMulAut_eq_conj x q⟩⟩
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
