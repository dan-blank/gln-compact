import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.VisibleTransport.TransportedVisibility
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.Clusters02

namespace AbsoluteGrothendieck.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
open Classical AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]

theorem cl_rec {α : ℕ → Type} (i : ℕ) (ne : ∀ l, Nonempty (α l)) (a : α i) (R : ∀ l, α l → α (l + 1) → Prop)
    (h : ∀ l x, ∃ y, R l x y) : ∃ c : ∀ l, α l, c i = a ∧ ∀ l, i ≤ l → R l (c l) (c (l + 1)) := by
  choose nx hnx using h
  refine ⟨fun l => Nat.rec (motive := α) (if h : i = 0 then cast (congrArg α h) a else Classical.choice (ne 0))
    (fun l x => if h : i = l + 1 then cast (congrArg α h) a else nx l x) l, ?_, fun l hl => ?_⟩
  · cases i with
    | zero => exact dif_pos rfl
    | succ k => exact dif_pos rfl
  · have h : ¬ i = l + 1 := by omega
    simp only [dif_neg h]
    exact hnx _ _

theorem cl_eqv_symm {X : Ctx p} {M : L0.Mod X} (z : Pt M) {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β y x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨0 - a, by rw [cl_beta_sub, cl_beta_zero]; ring⟩

theorem cl_eqv_trans {X : Ctx p} {M : L0.Mod X} (z : Pt M) {x y w : z.G.CC} (h : Eqv z.β x y) (h' : Eqv z.β y w) :
    Eqv z.β x w := by
  obtain ⟨a, rfl⟩ := h
  obtain ⟨b, rfl⟩ := h'
  exact ⟨a + b, by rw [cl_beta_add]; ring⟩

variable {X : Ctx p} {A : Arith X} 

end
end AbsoluteGrothendieck.LevelTower.Cl
