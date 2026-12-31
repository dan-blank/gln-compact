import GaussianModel.FormsAsCovers.RankModules.Charts.Basic

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Slicing GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Hall.Angles Filter Topology

@[simps sub] def Chart.comap {D C : Type*} [Category D] [Preadditive D] [Category C] [Preadditive C] {N : D} {X : C} {L : Lin} (Φ : Chart X L)
    (H : D ⥤ C) [H.Additive] (e : H.obj N ≅ X) : Chart N L where
  op := Φ.op.comp (.mk' (e.conj.toMonoidHom.comp (H.mapEnd N)) fun (u v : N ⟶ N) =>
    show e.inv ≫ H.map (u + v) ≫ e.hom = e.inv ≫ H.map u ≫ e.hom + e.inv ≫ H.map v ≫ e.hom by simp)
  sub f := Φ.sub (H.map f ≫ e.hom)
  sub_id := top_unique (by simpa [Φ.sub_id] using Φ.sub_comp_le e.inv e.hom)
  sub_comp f u := Eq.trans (by simp) (Φ.sub_comp (H.map f ≫ e.hom) (e.inv ≫ H.map u ≫ e.hom))
  sub_comp_le g f := by simpa using Φ.sub_comp_le ..
  sub_add_le f g := by simpa using Φ.sub_add_le ..

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {F : RankFn D} {η : ℝ} {A B N : D}

end FormsAsCovers.Labels
