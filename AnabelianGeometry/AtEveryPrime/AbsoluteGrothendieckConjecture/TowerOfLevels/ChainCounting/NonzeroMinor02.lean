import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.NonzeroMinor02
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.Pair


namespace AbsoluteGrothendieck.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M)

theorem aut_fixes_beta₂_atEveryPrime (σ : z.G.De) (a : M.B) : σ.1 (z.β a) = z.β a := by
  simp only [PtAtEveryPrime.β, map_sum, map_mul, fix_io, fix_θ]

theorem aut_pow_apply_eq_add_beta_nsmul_atEveryPrime (x : z.G.CC) (σ : z.G.De) (a : M.B) (h : σ.1 x = x + z.β a) (d : ℕ) :
    (σ ^ d).1 x = x + z.β (d • a) := by
  induction d with
  | zero => rw [pow_zero, zero_smul, point_beta_zero₆_atEveryPrime, add_zero]; rfl
  | succ d ih =>
    have e : (σ ^ (d + 1)).1 x = σ.1 ((σ ^ d).1 x) := by rw [pow_succ']; rfl
    rw [e, ih, map_add, h, aut_fixes_beta₂_atEveryPrime, succ_nsmul, top_beta_add_atEveryPrime]; ring

def hasNonzeroMinorPairAtEveryPrime (c k : ℕ) (x : z.G.CC) : Prop := ∃ (σ τ : z.G.De) (a b : M.B),
  σ.1 x = x + z.β a ∧ τ.1 x = x + z.β b ∧ ∃ i j, ¬ (p : ℤ_[p]) ^ k ∣ (c : ℤ_[p]) * (a i * b j - a j * b i)

end

end AbsoluteGrothendieck.LevelTower.Cn
