import GaussianModel.SteinbergRankThree.Picard.Minors.Triangulation.FanTriangulation

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function

variable [Datum] {ι κ : Type} [Finite ι] {f : Pt ι → ℝ} {x y z : Pt ι}

theorem exists_mesh (F : Finset (Pt ι → ℝ)) (h : ∀ f ∈ F, IsPiecewiseLinear f) : ∃ M : Mesh ι, ∀ f ∈ F, M.Linear f := by
  choose G n k using fun f : F => Mesh.exists_conical (h f f.2)
  obtain ⟨_, T, t, l⟩ := Fan.exists_tiles (Set.finite_iUnion n)
  exact ⟨t.mesh, fun f m z => let ⟨g, m, c, e⟩ := k ⟨f, m⟩ z; (t.finsum_lift (l g (Set.mem_iUnion_of_mem _ m) c) e).symm⟩

namespace Mesh

variable {M : Mesh ι} {F : Pt ι → Pt ι → ℝ} {v : κ → Corner ι}

omit [Finite ι]

theorem Linear.smul (h : M.Linear f) (γ : ι → Γ) : M.Linear fun z => f (γ • z) := fun z =>
  (h _).trans ((finsum_comp_equiv (MulAction.toPerm γ)).symm.trans (by simp [M.smul]))

end Mesh

end SteinbergRankThree.Picard.Minors
