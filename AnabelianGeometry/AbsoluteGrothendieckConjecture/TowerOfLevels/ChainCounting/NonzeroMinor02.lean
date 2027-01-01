import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.ChainCount

namespace AbsoluteGrothendieck.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

theorem fix_io {g : ℕ} (G : GaussField₂ p g) (σ : G.De) (c : ℂ_[p]) : σ.1 (G.io c) = G.io c := by
  refine σ.2.2 _ ?_
  show G.io c ∈ (G.FF : Set G.CC)
  rw [G.FF_eq]
  exact subset_closure (Subfield.subset_closure (Or.inl ((G.memIffMemRangeEmbedding _).mpr ⟨c, rfl⟩)))

theorem fix_θ {g : ℕ} (G : GaussField₂ p g) (σ : G.De) (j : Fin g) : σ.1 (G.θ j) = G.θ j := by
  refine σ.2.2 _ ?_
  show G.θ j ∈ (G.FF : Set G.CC)
  rw [G.FF_eq]
  exact subset_closure (Subfield.subset_closure (Or.inr ⟨j, rfl⟩))

variable {X : Ctx p} {M : L0.Mod X} (z : Pt M)

theorem aut_fixes_beta₂ (σ : z.G.De) (a : M.B) : σ.1 (z.β a) = z.β a := by
  simp only [Pt.β, map_sum, map_mul, fix_io, fix_θ]

theorem aut_pow_apply_eq_add_beta_nsmul (x : z.G.CC) (σ : z.G.De) (a : M.B) (h : σ.1 x = x + z.β a) (d : ℕ) :
    (σ ^ d).1 x = x + z.β (d • a) := by
  induction d with
  | zero => rw [pow_zero, zero_smul, point_beta_zero₆, add_zero]; rfl
  | succ d ih =>
    have e : (σ ^ (d + 1)).1 x = σ.1 ((σ ^ d).1 x) := by rw [pow_succ']; rfl
    rw [e, ih, map_add, h, aut_fixes_beta₂, succ_nsmul, top_beta_add]; ring

def hasNonzeroMinorPair (c k : ℕ) (x : z.G.CC) : Prop := ∃ (σ τ : z.G.De) (a b : M.B),
  σ.1 x = x + z.β a ∧ τ.1 x = x + z.β b ∧ ∃ i j, ¬ (p : ℤ_[p]) ^ k ∣ (c : ℤ_[p]) * (a i * b j - a j * b i)

end
end AbsoluteGrothendieck.LevelTower.Cn
