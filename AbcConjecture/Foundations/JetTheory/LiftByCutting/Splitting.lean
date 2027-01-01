module

public import AbcConjecture.Foundations.JetTheory.LiftByCutting.Plane

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.CutLift
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {η l : ℝ} {D : Digits W} {G : UniformVariablePoint W j}

theorem exists_conj {Γ : Type} [Fintype Γ] {E E' : NameSampleSpace → Γ} (h : Unif E) (h' : Unif E') : ∃ g : Ren, variableMap₂ g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

theorem g_near (g : Ren) {Ξ x y : W.M.F} (h : Near Ξ x y) : Near (g • Ξ) (g • x) (g • y) :=
  le_antisymm ((dRay_mono fun t => by rw [← smul_comm, ← g_box, ← g_box, _root_.dist_smul]).trans_eq h)
    (dRay_nonneg _ _ _)

variable [W.IsDense] {O : InvMember D η l G} (h : Par p η l) (hG : Good D η l j G) {u Φ : W.M.F}
include h hG
theorem Lim.exchange (hΦ : Lim O u Φ) : Φ ⊞₂ WindowUpperEndNNReal η l • G.up (j + 1) (vE p j 2) =
    rho _ ιE (swp p j 1 2) • Φ ⊞₂ WindowUpperEndNNReal η l • G.up (j + 1) (vE p j 1) := by
  have s₀ : fr (swp p j 1 2) 0 = eA 0 := swap_basisVec 1 2 0
  have s₁ : fr (swp p j 1 2) 1 = eA 2 := swap_basisVec 1 2 1
  obtain ⟨m, gr, -⟩ := hΦ.move h hG (swp p j 1 2)
  have m' := BlockConeClosure.mem_frameConeClosure_of_mem_blockConeClosure (BlockConeClosure.sp h hG (frameSpan_pair (g' := 1) s₀ s₁) m)
  have cone := (cone_frameConeClosure h hG (1 : FinitaryGLZModPow p j)).1
  have mG := fun a => cone.smul (WindowUpperEndNNReal η l) _ (up_frame_mem_frameConeClosure h hG O 1 a)
  have kG := fun a => O.Z.fibCone_keptAll.cone.smul (WindowUpperEndNNReal η l) _ (O.keptAll_G h hG (reduceVecModP_eA_ne a))
  have kV := fun a b => O.Z.fibCone_keptAll.cone.smul (WindowUpperEndNNReal η l) _ (keptAll_V O h hG (reduceVecModP_eA_ne a) (reduceVecModP_eA_ne b))
  have V : ∀ a b c, (O.G' (eA a) ⊞₂ O.G' (eA b)) ⊞₂ O.G' (eA c) =
      O.gr ((G.up (j + 1) (vE p j a) ⊞₂ G.up (j + 1) (vE p j b)) ⊞₂ G.up (j + 1) (vE p j c)) := fun a b c => by
    have mem := up_frame_mem_frameConeClosure h hG O 1
    exact ((gr_frameConeClosure h hG O.T (cone.box _ (mem a) _ (mem b)) (mem c)).2.1.trans
      (congrArg (· ⊞₂ _) (gr_frameConeClosure h hG O.T (mem a) (mem b)).2.1)).symm
  obtain ⟨u₀, u₁₂, ind⟩ := unif_pair_iff.1 (unif_three.comp (balanced_equiv (Equiv.prodAssoc _ _ _)) :
    Unif (pair (vE p j 0) (vP p j 1 2)))
  have assoc := fun {y y'} => fun hy hy' =>
    (N_cancel_var ind (y := y) (y' := y') ((isNormalPoint_up_succ h hG).inN _ u₀) ((isNormalPoint_up_succ h hG).eqv.fix u₀) hy hy').2
  have f₁ := ((isNormalPoint_up_succ h hG).eqv.fix (gen_carryVariable 1).unif).mono (funOf_fst _ (vE p j 2))
  have f₂ := ((isNormalPoint_up_succ h hG).eqv.fix (gen_carryVariable 2).unif).mono (funOf_snd (vE p j 1) _)
  refine dist_eq_zero.1 ((gr_frameConeClosure h hG O.T (cone.box _ (BlockConeClosure.mem_frameConeClosure_of_mem_blockConeClosure hΦ.cu) _ (mG 2))
    (cone.box _ m' _ (mG 1))).1.symm.trans ?_)
  rw [(gr_frameConeClosure h hG O.T (BlockConeClosure.mem_frameConeClosure_of_mem_blockConeClosure hΦ.cu) (mG 2)).2.1, (gr_frameConeClosure h hG O.T m' (mG 1)).2.1, O.T.gr_smul, O.T.gr_smul,
    dist_eq_zero]
  change O.gr _ ⊞₂ _ • O.G' (eA 2) = O.gr _ ⊞₂ _ • O.G' (eA 1)
  rw [hΦ.gr, gr, s₀, s₁, xiG, xiG, kept_swap (isBoundedBorelProfile_psi η l) (kV 0 1) (kG 2) (reduceVecModP_eA_ne 0),
    kept_swap (isBoundedBorelProfile_psi η l) (kV 0 2) (kG 1) (reduceVecModP_eA_ne 0), ← smul_box, ← smul_box, V, V, ← assoc f₁ f₂,
    ← assoc f₂ f₁, box_comm (G.up _ (vE p j 1))]

theorem Lim.split (hΦ : Lim O u Φ) : Φ = WindowUpperEndNNReal η l • G.up (j + 1) (vE p j 1) ⊞₂ prZ (vE p j 0) Φ := by
  have fix := hΦ.fix h hG
  have nG := isNormalPoint_smul (isNormalPoint_up_succ h hG) (WindowUpperEndNNReal η l)
  have t₀ : variableMap₂ (rho _ ιE (swp p j 1 2)) (vE p j 0) = vE p j 0 := (renameVar_rho_fE _ _).trans (congrArg fE (swap_basisVec 1 2 0))
  have t₁ : variableMap₂ (rho _ ιE (swp p j 1 2)) (vE p j 1) = vE p j 2 := (renameVar_rho_fE _ _).trans (congrArg fE (swap_basisVec 1 2 1))
  have fix' : Fix (vP p j 0 2) (rho _ ιE (swp p j 1 2) • Φ) := by
    rw [vP, ← t₀, ← t₁]
    exact fix.smul _
  have e := congrArg (prZ (vP p j 0 1)) (hΦ.exchange h hG)
  have cone := cone_fix (X := W.M.F) (vP p j 0 1)
  rw [box_comm, box_comm (_ • Φ), proj_box_eq_of_indep (unif_pair_iff.1 unif_three).2.2.symm (fun _ _ e => e)
      (nG.inN _ (gen_carryVariable 2).unif) (nG.eqv.fix (gen_carryVariable 2).unif) fix, prZ, proj_eq_self (cone.1.cconv cone.2) fix,
    proj_congr_of_funOf (Z := vP p j 0 1) (Z' := vP p j 1 0) (funOf_comp _ Prod.swap) (funOf_comp _ Prod.swap),
    proj_pair_box_left (unif_pair_iff.1 (unif_mid unif_three)).2.2 (funOf_fst _ _) (nG.inN _ (gen_carryVariable 1).unif)
      (nG.eqv.fix (gen_carryVariable 1).unif) fix'] at e
  have keep := renaming_smul_proj (rho _ ιE (swp p j 1 2)) (vE p j 0) Φ
  have f₀ : Fix (vE p j 0) (prZ (vE p j 0) Φ) := (proj_cone (cone_fix _).1 (cone_fix _).2 Φ).1
  rw [t₀, f₀ _ t₀] at keep
  rwa [← keep] at e

end AbcFoundations.JetTheory.CutLift
