module

public import AbcConjecture.Foundations.JetTheory.Lifts.Induction.Basic
import AbcConjecture.Foundations.Places.Words

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Chain
open HCone

variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ} (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)

include h₀
include hA
omit hA h₀ in
theorem clip_projection_base_case {p : Nat.Primes} {lam η : ℝ} (S : Site (p := p) (A.res p) n lam η) {q q' : ℕ} [NeZero q]
    (hq : 2 ≤ q) (B : Box q q') {u : S.W.M.F} {w : A.M.F} {j : ℕ} {δ e : ℝ} {R : ℝ≥0} (hw : InRange w R)
    (hsh : Sh S.T j δ (readOn B.X6 (prZ B.X6 u))) (near : dist (B.g 6 • A.reduceFiltration p w) (S.inc (prZ B.X6 u)) ≤ e) :
    ∃ yo, Sh S.T j (δ + 4 * e) yo ∧ InRange (yo B.X) R ∧ dist (A.reduceFiltration p w) (S.inc (yo B.X)) ≤ e := by
  have hX := unif_name hq B.lX
  have back : variableMap₂ (B.g 6)⁻¹ B.X6 = B.X := varMove_inv_cancel_left _ _
  set x := (B.g 6)⁻¹ • prZ B.X6 u with hx
  have read : readOn B.X6 (prZ B.X6 u) B.X = x := by rw [← back]; exact readOn_spec (fix_fixedProj _ _) _
  have fix : Fix B.X x := back ▸ (fix_fixedProj B.X6 u).smul _
  have near₀ : dist (A.reduceFiltration p w) (S.inc x) ≤ e := by
    rwa [hx, S.inc_act, ← dist_smul (B.g 6), smul_inv_smul]
  have near₁ : dist (A.reduceFiltration p w) (S.inc (x.clip R)) ≤ e := by
    rw [S.inclusion_clip₂, ← ((inRange_reduction_and_onMesh_reduction (δ := 0) p).1 hw).clip_eq_self_of_inRange]
    exact le_trans (by simpa using (Fil.lipschitzWith_one_clip R).dist_le_mul _ _) near₀
  obtain ⟨eqv, at_X⟩ := readOn_eqv hX (y := x.clip R) fun g hg => by rw [renaming_smul_clip, fix g hg]
  refine ⟨readOn B.X (x.clip R), (hsh.near eqv hX (e := 2 * e) ?_).mono (by linarith), ?_, ?_⟩
  · rw [read, at_X, ← S.inc_dist]
    linarith [dist_triangle_left (S.inc x) (S.inc (x.clip R)) (A.reduceFiltration p w)]
  · rw [at_X]
    exact inRange_clip_self R x
  · rwa [at_X]

end AbcFoundations.JetTheory.Chain
