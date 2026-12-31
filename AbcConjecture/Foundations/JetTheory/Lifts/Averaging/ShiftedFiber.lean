module

public import AbcConjecture.Foundations.JetTheory.Lifts.Averaging.FiberAtSix

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Lift
open HCone

section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
theorem entropy_coordinateRestriction : H (CoordinateRestriction₂ B.I) = Real.log q + Real.log q' := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  have unif := B.unif h h'
  rw [← le_antisymm (H_mono (uniform_coordinateRestriction _).1 (B.funOf_coordinateRestriction₃ h h').1) (H_mono unif.1 (B.funOf_coordinateRestriction₃ h h').2), unif.H,
    Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (NeZero.ne _) (NeZero.ne _)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense]
theorem shadow_eq_fixedProj (hp : 7 ≤ p) (θ : ℝ≥0) {z : W.M.F} (hz : Fix (pair B.X B.Y) z) : cQ θ B z =
    prZ (CoordinateRestriction₂ B.I) (hZ p (fun v => (n3 v : ℤ)) (fun v => B.g (n3 v) • z) 6 ⊞₂ θ • negCoordinateFiltration W B.I) := by
  have label : ∀ v, Fix (CoordinateRestriction₂ B.I) (B.g v • z) := fun v =>
    ((hz.mono (B.funOf_coordinateRestriction₃ h h').1).smul (B.g v)).mono fun ω ω' e => (B.ren v).inv.2 ω ω' e
  have fix : Fix (CoordinateRestriction₂ B.I) (hZ p (fun v => (n3 v : ℤ)) (fun v => B.g (n3 v) • z) 6) := fun g hg => by
    rw [smul_integerNodeFiber (threeNodes_injective_algebraicClosure hp)]
    exact congrArg (hZ p _ · 6) (funext fun v => label _ g hg)
  rw [cQ, cut_eq (B := Blk.names B.I) (T := CoordinateRestriction₂ B.I) rfl fix, Blk.neg, Blk.names, one_smul]
end Shadow

theorem norm_fixedProj_le {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Γ : Type} (Z : NameSampleSpace → Γ) (u : W.M.F) :
    nrm (prZ Z u) ≤ nrm u := by
  have cc := (cone_fix (X := W.M.F) Z).1.cconv (cone_fix Z).2
  have := (Hadamard.proj_lip cc).dist_le_mul u 0
  rwa [Hadamard.proj_eq_self cc (cone_fix Z).1.zero, NNReal.coe_one, one_mul] at this

theorem thetaNNReal_le_two_mul {s : Sc} (h : 0 ≤ s.lam) : (thetaNNReal s.eta s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ s.eta := sq_nonneg _
  rw [thetaNNReal, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by positivity)

variable {A : Arith} {d : Degree A} {C : ℝ} {C₀ : ℕ}

end AbcFoundations.JetTheory.Lift
