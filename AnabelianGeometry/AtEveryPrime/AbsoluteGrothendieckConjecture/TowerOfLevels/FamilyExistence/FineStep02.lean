import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.FamilyExistence.FineStep02
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02


namespace AbsoluteGrothendieck.LevelTower.Fm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
open AbsoluteGrothendieck.W77 (cHAtEveryPrime scAtEveryPrime)
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem step_property_transfer_of_forms_atEveryPrime {M M' : L0.ModAtEveryPrime X} {z0 : PtAtEveryPrime M} (Q : ∀ z1 : PtAtEveryPrime M', StepAtEveryPrime z0 z1 → Prop) (z1 : PtAtEveryPrime M') (s : StepAtEveryPrime z0 z1)
    (c : Fin (M'.d + 1) → Fin M'.h → ℂ_[p]) (h : c = z1.c) (wt : ∀ j, M'.FormHasWeight 1 (c j)) (ind : LinearIndependent ℂ_[p] c)
    (hc : ∀ j a, form (c (s.ι j)) a = form (z0.c j) (s.π a)) (hQ : Q z1 s) :
    Q ⟨c, wt, ind, z1.G⟩ ⟨s.k, s.hV, s.π, s.hπ, s.ι, hc, s.φ, s.φ_norm, s.mapCompEmbedding, s.φ_θ⟩ := by
  subst h
  exact hQ

theorem pt_scale_zero_exponent_atEveryPrime {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) : scAtEveryPrime z (fun _ => 0) = z := by
  have h : ∀ (c : Fin (M.d + 1) → Fin M.h → ℂ_[p]) (_ : c = z.c) wt ind, (⟨c, wt, ind, z.G⟩ : PtAtEveryPrime M) = z := by
    intro c h wt ind
    subst h
    rfl
  exact h _ (funext fun j => by simp) _ _

def isFineLevelStepAtEveryPrime (t : ℕ) {M M' : L0.ModAtEveryPrime X} {z0 : PtAtEveryPrime M} (z1 : PtAtEveryPrime M') (s : StepAtEveryPrime z0 z1) : Prop :=
  z1.Level ∧ (∃ μ C : ℝ, μ ≤ (p : ℝ) ^ (-(t : ℝ)) ∧ s.Fine μ C) ∧
  (∀ x', z1.Cl x' → ∀ i j, ‖z1.eta x' i (s.ι j)‖ ≤ (p : ℝ) ^ ((s.k : ℝ) + cHAtEveryPrime M)) ∧
  ∀ (T : TrAtEveryPrime z0 z0) (T' : TrAtEveryPrime z1 z1) (v : X.F), T'.y.Conj v → s.Compat s T T' → ∀ x' κ, z1.Cl x' →
    s.Clu x' κ → s.Clu (T'.map x') (T.map κ)

end

end AbsoluteGrothendieck.LevelTower.Fm
