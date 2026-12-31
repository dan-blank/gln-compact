import GaussianModel.SteinbergRankThree.Descent.BaseChange.FieldMaps

noncomputable section

namespace SteinbergRankThree.Descent.Base.Over.Hom

open GaussianFoundations GaussianFoundations.Galois Maass Filter

variable {G : HaarGroup} {A : Base G} {B C : A.Over} (f : B.Hom C) {ι : Type} [Finite ι] {X : B.Ω.Sub ι} {U : Set Site}

theorem range_ground {X : A.Ω.Sub ι} (x : A.v.const X) : (C.const.comp f.emb).range (C.ground.emb X) := by
  obtain ⟨X, -, rfl⟩ := A.const_eq.le x
  exact ⟨B.base X, trivial, ((C.ground_const X).trans (by rw [← f.comm]; rfl)).symm⟩

def var : C.S.Var :=
  let F : C.S.Ground :=
    { C.v.toGround with
      const := (C.const.comp f.emb).range
      rich := SitedFieldEmbedding.rich_range _
      const_space h := by
        obtain ⟨T, m, rfl⟩ := C.frames_eq.le h
        exact C.ground.map_space m ▸ f.range_ground (A.v.const_space m)
      const_D {_ _ ψ} h h' d a b := by
        obtain ⟨T, m, rfl⟩ := C.frames_eq.le h
        obtain ⟨T', m', rfl⟩ := C.frames_eq.le h'
        have fits {T} (m : T ∈ A.v.frames) (a : C.S.Fits (C.ground.frame T) ψ) : A.S.Fits T ψ :=
          ⟨A.v.subset m, C.nhd_eq ▸ a.small, C.bound_eq ▸ a.wide.trans_eq ((C.ground.width_eq m).trans (one_mul _))⟩
        rw [C.ground.sites_eq m, C.ground.sites_eq m'] at d
        simpa only [C.ground.map_D m m' d (fits m a) (fits m' b), Scaling.one_app] using f.range_ground (A.v.const_D m m' d (fits m a) (fits m' b)) }
  ⟨F, C.v.pt, C.v.generic.anti ⟨(SitedFieldEmbedding.range_le _).2 fun _ _ _ => C.const_eq.ge (C.const.range_self _), le_rfl⟩⟩

instance {k : Lin} [Tensor k] [Complete k] [IsRich k] {j : SitedFieldEmbedding A.k k} (f : B.Hom (A.extend j)) : f.var.Pointed :=
  ⟨(A.change j).rational.mono fun _ h T m ψ => have ⟨X, _, e⟩ := h T m ψ; ⟨B.base X, trivial, congr((A.extend j).const ($f.comm X)).trans e⟩⟩

end SteinbergRankThree.Descent.Base.Over.Hom
