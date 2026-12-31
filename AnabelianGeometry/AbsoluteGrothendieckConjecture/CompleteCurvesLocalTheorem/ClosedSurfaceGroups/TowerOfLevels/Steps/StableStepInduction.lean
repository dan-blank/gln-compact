import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

structure sc_B0 {X : Ctx p} (A : Arith X.toBase) where
  M : Mod X
  z : Pt M
  full : M.IsFull
  alg : z.Alg A
  lev : z.Level
  n3 : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → V ≤ M.V → AnyGenusAbelChow.N3 X V
  E0 : Subgroup (ArithSemidirectProduct A)
  U0 : Subgroup (padicAbsGaloisGroup p)
  U0_open : IsOpen (U0 : Set (padicAbsGaloisGroup p))
  U0_le : U0 ≤ A.G1
  mem0 : ∀ e : ArithSemidirectProduct A, e ∈ E0 ↔ e.left ∈ M.V ∧ gl e ∈ U0
  law : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U0 → ∀ v ∈ M.V, A.ρ1 u v ∈ M.V ∧
    ∀ j, form (z.c j) (M.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form (z.c j) (M.ab v)

structure sc_St {X : Ctx p} {A : Arith X.toBase} (b : sc_B0 A) where
  M : Mod X
  z : Pt M
  full : M.IsFull
  alg : z.Alg A
  N : ArithSemidirectProduct A → Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) ℂ_[p]
  N_int : ∀ e ∈ b.E0, ∀ i j, ‖N e i j‖ ≤ 1
  N_eq : ∀ e ∈ b.E0, ∀ v ∈ M.V, cj e v ∈ M.V ∧ ∀ i, form (z.c i) (M.ab (cj e v)) =
    chi p (gl e) * ∑ j, N e i j * gl e • form (z.c j) (M.ab v)

def StableStepExtension {X : Ctx p} {A : Arith X.toBase} (b : sc_B0 A) : Prop :=
  ∀ (L : sc_St b) (k : ℕ), 1 ≤ k → ∃ (L' : sc_St b) (s : Step L.z L'.z), s.k = k ∧ ∀ e ∈ b.E0, s.Blk s (L'.N e)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sc_ab_conj {X : Ctx p} (M : Mod X) {w x : X.F} (hw : w ∈ M.V) (hx : x ∈ M.V) :
    M.ab (w * x * w⁻¹) = M.ab x := by
  obtain ⟨-, -, act, c, up, U, hpair, -⟩ := (exists_pair_foxDerivationMatrix₂ M)
  funext i
  have h : ∀ x ∈ M.V, ∀ y ∈ M.V, M.ab (x * y) i = M.ab x i + M.ab y i := (hpair.2.2.1 i).2
  have h1 : M.ab 1 i = 0 := by
    have := h 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one] at this
    linear_combination -this
  have h2 : M.ab w i + M.ab w⁻¹ i = 0 := by
    rw [← h w hw w⁻¹ (inv_mem hw), mul_inv_cancel, h1]
  rw [h (w * x) (mul_mem hw hx) w⁻¹ (inv_mem hw), h w hw x hx]
  linear_combination h2

def sc_L0 {X : Ctx p} {A : Arith X.toBase} (b : sc_B0 A) : sc_St b where
  M := b.M
  z := b.z
  full := b.full
  alg := b.alg
  N := fun _ => 1
  N_int := fun e _ i j => by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  N_eq := fun e he v hv => by
    have he' := (b.mem0 e).1 he
    have h := b.law e.right he'.2 v hv
    refine ⟨mul_mem (mul_mem he'.1 h.1) (inv_mem he'.1), fun i => ?_⟩
    simp only [cj]
    rw [sc_ab_conj b.M he'.1 h.1, h.2 i]
    simp [Matrix.one_apply]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
end

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {X : Ctx p} {A : Arith X.toBase} {b : sc_B0 A} (hc : StableStepExtension b) (κ : Kap X)

def sc_kf (L : sc_St b) : ℕ := max 1 (κ b.M b.z L.M)

def sc_next (L : sc_St b) : sc_St b := Classical.choose (hc L (sc_kf κ L) (le_max_left _ _))

def sc_step (L : sc_St b) : Step L.z (sc_next hc κ L).z :=
  Classical.choose (Classical.choose_spec (hc L (sc_kf κ L) (le_max_left _ _)))

theorem sc_step_spec (L : sc_St b) : (sc_step hc κ L).k = sc_kf κ L ∧
    ∀ e ∈ b.E0, (sc_step hc κ L).Blk (sc_step hc κ L) ((sc_next hc κ L).N e) :=
  Classical.choose_spec (Classical.choose_spec (hc L (sc_kf κ L) (le_max_left _ _)))

def sc_seq (l : ℕ) : sc_St b := Nat.rec (sc_L0 b) (fun _ L => sc_next hc κ L) l

theorem sc_seq_le (l : ℕ) : (sc_seq hc κ l).M.V ≤ b.M.V := by
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact fun v hv => ih (((sc_step hc κ (sc_seq hc κ l)).hV v).1 hv).1

def sc_mk : Sc A where
  M l := (sc_seq hc κ l).M
  z l := (sc_seq hc κ l).z
  s l := sc_step hc κ (sc_seq hc κ l)
  full l := (sc_seq hc κ l).full
  kpos l := by rw [(sc_step_spec hc κ _).1]; exact le_max_left _ _
  alg l := (sc_seq hc κ l).alg
  lev0 := b.lev
  E0 := b.E0
  U0 := b.U0
  U0_open := b.U0_open
  mem0 := b.mem0
  N l := (sc_seq hc κ l).N
  N_int l := (sc_seq hc κ l).N_int
  N_eq l := (sc_seq hc κ l).N_eq
  N_zero _ _ := rfl
  N_blk l := (sc_step_spec hc κ (sc_seq hc κ l)).2
  n3 l := b.n3 _ (exists_pair_foxDerivationMatrix₂ (sc_seq hc κ l).M).1 (sc_seq_le hc κ l)

end

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Sc
end
