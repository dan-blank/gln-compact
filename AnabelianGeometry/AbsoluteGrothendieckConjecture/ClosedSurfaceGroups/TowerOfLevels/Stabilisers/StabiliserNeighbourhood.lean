import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Stabilisers.FreeChainStabiliser

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

def chainStabilizer (hNL : LevelMatricesCocycle p) (y : ∀ l, Φ.J l → Φ.C 0) : Subgroup X.F := ⨅ l, levelPointStabilizer Φ hNL l (y l) 0

variable (p) in
def limitSubgroupInProcyclic (hNL : LevelMatricesCocycle p) : Prop := ∀ (X : Ctx p) (A : Arith X.toBase), G0 X → ∃ κ : Kap X, ∀ Φ : Fam A, Φ.Big κ →
    ∀ a y, Φ.Chain a y → ∃ c : X.F, chainStabilizer Φ hNL y ≤ Cyc c

variable (p) in
def procyclicLimitSubgroupTrivial (hNL : LevelMatricesCocycle p) : Prop := ∀ (X : Ctx p) (A : Arith X.toBase), G0 X → ∃ κ : Kap X, ∀ Φ : Fam A, Φ.Big κ →
    ∀ a y, Φ.Chain a y → ∀ c : X.F, chainStabilizer Φ hNL y ≤ Cyc c → chainStabilizer Φ hNL y = ⊥

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Cn
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {M : L0.Mod X} (z : Pt M)

theorem De_apply_beta (σ : z.G.De) (a : M.B) : σ.1 (z.β a) = z.β a := by
  simp only [Pt.β, map_sum, map_mul, fix_io, fix_θ]

theorem pow_apply_eq_add_beta_nsmul (x : z.G.CC) (σ : z.G.De) (a : M.B) (h : σ.1 x = x + z.β a) (d : ℕ) :
    (σ ^ d).1 x = x + z.β (d • a) := by
  induction d with
  | zero => rw [pow_zero, zero_smul, pointBlocks_beta_zero, add_zero]; rfl
  | succ d ih =>
    have e : (σ ^ (d + 1)).1 x = σ.1 ((σ ^ d).1 x) := by rw [pow_succ']; rfl
    rw [e, ih, map_add, h, De_apply_beta, succ_nsmul, top_beta_add]; ring

def hasPeriodPairWithNonzeroMinor (c k : ℕ) (x : z.G.CC) : Prop := ∃ (σ τ : z.G.De) (a b : M.B),
  σ.1 x = x + z.β a ∧ τ.1 x = x + z.β b ∧ ∃ i j, ¬ (p : ℤ_[p]) ^ k ∣ (c : ℤ_[p]) * (a i * b j - a j * b i)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.LevelTower.Cn
end
