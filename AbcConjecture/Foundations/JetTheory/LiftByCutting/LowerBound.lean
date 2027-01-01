module

public import AbcConjecture.Foundations.JetTheory.LiftByCutting.Curve

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.CutLift
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {η l : ℝ} {D : Digits W} {G : UniformVariablePoint W j}

section Cone
variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X] {u : ℕ → X} {x z : X} {c : ℝ}
theorem le_inner_barycenter (h : ∀ i, c ≤ ip (u i) z) (N : ℕ) : c ≤ ip (bar u N) z := by
  refine le_trans ?_ ((bar_spec u N).1 z)
  rw [le_div_iff₀ (by positivity)]
  simpa [mul_comm] using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ => h i
omit [Hadamard X] in
theorem le_inner_of_tendsto (lim : Tendsto u atTop (𝓝 x)) (h : ∀ i, c ≤ ip (u i) z) : c ≤ ip x z :=
  ge_of_tendsto' ((continuous_coneInner.tendsto (x, z)).comp (lim.prodMk_nhds tendsto_const_nhds)) h
end Cone

def xiG (O : InvMember D η l G) (a b : AA p j) : O.T.N.F :=
  WindowUpperEndNNReal η l • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (psi η l) (reduceVecModP a)
def xiD (D : Digits W) (η l : ℝ) (j : ℕ) : W.M.F :=
  dg D η l j (WindowUpperEndNNReal η l) (psi η l) (vE p j 0) ⊞₂ dg D η l j (WindowUpperEndNNReal η l) 0 (vE p j 1)

theorem inner_le_inner_gr₂ (O : InvMember D η l G) (u u' : W.M.F) : ip u u' ≤ ip (O.gr u) (O.gr u') :=
  (Fil.inner_le_mapVal _ _ _ u u').1
theorem nrm_gr (O : InvMember D η l G) (u : W.M.F) : nrm (O.gr u) = nrm u := (Fil.inner_le_mapVal _ _ _ u u).2

variable [W.IsDense] (O : InvMember D η l G) (h : Par p η l) (hG : Good D η l j G)
include h hG
theorem isNormalPoint_up_succ : IsNormalPoint (G.up (j + 1)) := (hG.read_up h j.le_succ).1
theorem gr_V₂ {a b : ℕ} (hab : a ≠ b) :
    O.G' (eA a) ⊞₂ O.G' (eA b) = O.gr (G.up (j + 1) (vE p j a) ⊞₂ G.up (j + 1) (vE p j b)) :=
  (gr_V O h hG 1 hab).trans (by rw [FrameBlockSum, finsetBox_pair hab]; rfl)
theorem keptAll_V {a b : AA p j} (ha : reduceVecModP a ≠ 0) (hb : reduceVecModP b ≠ 0) : O.Z.KeptAll (O.G' a ⊞₂ O.G' b) :=
  O.Z.fibCone_keptAll.cone.box _ (O.keptAll_G h hG ha) _ (O.keptAll_G h hG hb)
theorem nrm_G {L : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif L) : nrm (G.up (j + 1) L) ^ 2 = j * wd η :=
  hG.nrm_sq h (hL.comp (balanced_red j.le_succ))
theorem inner_up_up_eq_zero_of_unif_pair {L L' : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif (pair L L')) :
    ip (G.up (j + 1) L) (G.up (j + 1) L') = 0 :=
  let ⟨u, u', i⟩ := unif_pair_iff.1 hL
  N_var i ((isNormalPoint_up_succ h hG).inN L u) ((isNormalPoint_up_succ h hG).eqv.fix u) ((isNormalPoint_up_succ h hG).eqv.fix u')
theorem nrm_V : nrm (O.G' (eA 0) ⊞₂ O.G' (eA 1)) ^ 2 = 2 * (j * wd η) := by
  rw [gr_V₂ O h hG zero_ne_one, nrm_gr, nrm_box_sq, nrm_G h hG (gen_carryVariable 0).unif, nrm_G h hG (gen_carryVariable 1).unif,
    inner_up_up_eq_zero_of_unif_pair h hG (gen_two zero_ne_one).unif]
  ring
theorem inFrameCone_neg_block (g : FinitaryGLZModPow p j) (a : ℕ) : InFrameCone G g (Finsupp.single a (-1)) ((frBlk ιE g a).neg W) := by
  have := inFrameCone_theta h hG g (Finsupp.single a (-((1 : ℝ≥0) : ℝ)))
  rwa [theta_neg, one_smul] at this
omit [Fact p.Prime] [W.IsDense] h hG in
theorem Sp_frA_zero_one_eq (i : ℕ) : Sp (frA p j i) {0, 1} = Sp 1 {0, 1} :=
  frameSpan_pair ((frame_frA i).2.2 0 (by omega) (by omega)) ((frame_frA i).2.2 1 (by omega) (by omega))
theorem inFrameCone_negAt (i : ℕ) : InFrameCone G (frA p j i) (Finsupp.single 0 (-1) + Finsupp.single 1 (-1))
    (negAt W j (2 * i + 2) (2 * i + 3)) := by
  rw [← neg_planeBlock_frA, neg_planeBlock _ zero_ne_one]
  exact (inFrameCone_neg_block h hG _ 0).box h hG (inFrameCone_neg_block h hG _ 1)

variable {O} {γp γm : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
structure Lim (O : InvMember D η l G) (u Φ : W.M.F) : Prop where
  cu : Φ ∈ BlockConeClosure G 1 {0, 1} (WindowUpperEndNNReal η l)
  gr : O.gr Φ = xiG O (eA 0) (eA 1)
  on : LivesOn (namePair p j 0 1) Φ
  near : Near (xi₂ W j) Φ (xiD D η l j)
  cut : Fix (vP p j 0 1) Φ → cut W (theta η l) u = Φ

end AbcFoundations.JetTheory.CutLift
