import Reciprocity.FontaineMazur.WittVectors.TeichmullerSums
import GaussianModel.AbcAndZeta.Zeta.ApproximateHeightBound
import GaussianModel.AbcAndZeta.WittVanishing.DigitHeight.DivisorPairing

noncomputable section

open NumberField Function Discrete CatZeroCone EuclideanCone ModP DigitProfile Filter Topology
  Module LatticeBox FiltrationCone LocalFrame ResiduePoint ParabolicBundle LimitBundleFiltration
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Witt

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}

open scoped House

variable {P : ResiduePoint (𝓞 F)} {ν : ℝ≥0} {L : ℕ}

abbrev form (b : Fin L → 𝓞 F) (V V' : SampleSpace → ℤ) := diag F L V + (-b) • diag F L V'

variable (A) in
theorem red_form (hν : 0 < ν) {ε : ℝ≥0} (hε : ε ≠ 0) {b} (hb : b ∈ deep P ν L ε) {V V'}
    (hV : UniformMod one (P.p ^ L) V) (hV' : IsLocal V') : Full A P.p ν (form b V V') ∧
    P.red (stack A P.p ν (form b V V')) = P.red (stack A P.p ν (diag F L V)) := by
  have agree := (negligible A hν hε (T := (-b) • diag F L V') (hV'.comp fun n j => -b j * n) fun o => by
    convert zsmul_mem (neg_mem hb) (V' o) using 1
    funext j; simp [diag, mul_comm]).agree hV
  exact ⟨agree.left, agree.same.red_eq⟩

theorem composition (hν : 0 < ν) (B : LocalPairing A P) {ε : ℝ≥0} (hε : ε ≠ 0) {b b'}
    (hb : b ∈ deep P ν L ε) (hb' : b' ∈ deep P ν L ε) {V₀ V₁ V₂} (h₀ : UniformMod one (P.p ^ L) V₀)
    (h₁ : UniformMod one (P.p ^ L) V₁ (pair V₀ V₂)) (h₂ : IsLocal V₂) (δ δ' : ℝ≥0) :
    B.pair (stack A P.p ν (form b V₀ V₁)) (δ • stack A P.p ν (diag F L V₀)) +
      B.pair (stack A P.p ν (form b' V₁ V₂)) (δ' • stack A P.p ν (diag F L V₁)) ≤
    B.pair (stack A P.p ν (form (b * b') V₀ V₂)) ((δ + δ') • stack A P.p ν (diag F L V₀)) := by
  have on₀ := factorsThrough_pair_left V₀ V₂
  have on₂ := factorsThrough_pair_right V₀ V₂
  have apart := apart_stacks (A := A) hν (h₀.prodMk h₁ on₀)
  have f₀ := (stack_diag A hν h₀).1
  have f₁ := (stack_diag A hν h₁).1
  obtain ⟨full, reads⟩ := red_form A hν hε hb h₀ h₁.isLocal
  obtain ⟨full', reads'⟩ := red_form A hν hε hb' h₁.unconditional h₂
  obtain ⟨n, inv⟩ := exists_inverse A hν h₁
  have sum : form b V₀ V₁ + b • form b' V₁ V₂ = form (b * b') V₀ V₂ := by
    funext o j; simp [diag]; ring
  have on_Z : (form (b * b') V₀ V₂).FactorsThrough (pair V₀ V₂) := fun _ _ eq => by
    funext j; simp [diag, on₀ eq, on₂ eq]
  have on_Z₀ : (diag F L V₀).FactorsThrough (pair V₀ V₂) := fun _ _ eq => by
    funext j; simp [diag, on₀ eq]
  obtain ⟨full'', eq, first, second⟩ := inv.eliminate full full' reads' (reads ▸ apart) b (sum ▸ on_Z)
  rw [sum] at eq full''
  have splits := inv.splits full'' f₁ rfl on_Z
  have splits₀ := inv.splits f₀ f₁ rfl on_Z₀
  have both : stack A P.p ν (form b V₀ V₁) ∔ stack A P.p ν (diag F L V₁) =
      stack A P.p ν (diag F L V₀) ∔ stack A P.p ν (diag F L V₁) :=
    (translate f₀ f₁ (-b) ((P.inner_le_inner_red ..).trans apart)).2
  have kept : P.PreservesInner (stack A P.p ν (diag F L V₀)) (stack A P.p ν (diag F L V₁)) :=
    apart.trans (acute f₀ f₁)
  have norm : ‖stack A P.p ν (form b V₀ V₁)‖ ^ 2 = ‖stack A P.p ν (diag F L V₁)‖ ^ 2 :=
    full.norm_sq_eq.trans f₁.norm_sq_eq.symm
  have a₁ := acute full f₁
  have a₂ := acute full' f₀
  have a₃ := inv.acute (stack A P.p ν (diag F L V₀)) (FiltrationCone.dependsOnVar_digitPoint.mono on_Z₀)
  have a₄ := inv.acute (stack A P.p ν (form (b * b') V₀ V₂))
    (FiltrationCone.dependsOnVar_digitPoint.mono on_Z)
  generalize stack A P.p ν (diag F L V₀) = I₀, stack A P.p ν (diag F L V₁) = I₁,
    stack A P.p ν (form b V₀ V₁) = x, stack A P.p ν (form b' V₁ V₂) = x',
    stack A P.p ν (form (b * b') V₀ V₂) = x'' at *
  have kept' : P.PreservesInner I₀ (I₀ ∔ I₁) := by
    rw [PreservesInner, kept.red_coneAdd, inner_self_coneAdd, inner_self_coneAdd, P.norm_red,
      kept.inner_red_eq]
  have test : δ • I₀ ∔ δ' • (I₀ ∔ I₁) = (δ + δ') • I₀ ∔ δ' • I₁ := by
    rw [coneAdd_comm, coneAdd_comm I₀, smul_coneAdd, coneAdd_smul_coneAdd_smul, coneAdd_comm, add_comm]
  have one := B.le_pairing_coneAdd_right x ((kept'.symm.smul δ).symm.smul δ')
  rw [test, EuclideanCone.inner_smul_right, ← both, inner_self_coneAdd, norm] at one
  have two := B.le_pairing_coneAdd_right x' ((kept.smul δ').symm.smul (δ + δ'))
  rw [coneAdd_comm, EuclideanCone.inner_smul_right] at two
  have three := (inner_add_inner_le n ((δ + δ') • I₀) (δ' • I₁)).trans (B.inner_le_pairing ..)
  rw [EuclideanCone.inner_smul_right, EuclideanCone.inner_smul_right, inner_comm n, inner_comm n,
    (isOpposite_of_red inv.opposite).inner_eq_neg_norm_sq] at three
  have four := B.pairing_coneAdd (by simpa only [P.red_smul] using inv.opposite.smul δ')
    ((splits₀.smul (δ + δ')).smul_pair δ') (splits.smul_pair δ')
  rw [EuclideanCone.inner_smul_right, splits.symm.inner_eq_neg] at four
  have adds := B.pairing_add_le_pairing_coneAdd_left ((δ + δ') • I₀ ∔ δ' • I₁) first
  have adds' := B.pairing_add_le_pairing_coneAdd_left ((δ + δ') • I₀ ∔ δ' • I₁) second
  rw [← eq] at adds'
  linarith [mul_nonneg δ'.coe_nonneg a₁, mul_nonneg (δ + δ').coe_nonneg a₂,
    mul_nonneg (δ + δ').coe_nonneg a₃, mul_nonneg δ'.coe_nonneg a₄]

section Boxes

variable {p : ℕ}

variable (A ν) in
def graph (b : Fin L → 𝓞 F) (E E' : SampleSpace → Unit → ZMod (p ^ L)) : A :=
  stack A p ν (form b (boxRep one ∘ E) (boxRep one ∘ E'))

theorem pair_graph_congr (𝔭) (b : Fin L → 𝓞 F) (δ : ℝ≥0) {E E' G G' : SampleSpace → Unit → ZMod (p ^ L)}
    (hE : Uniform (pair E E')) (hG : Uniform (pair G G')) :
    (limitLatticePairing 𝔭).pair (graph A ν b E E') (δ • info A E) =
      (limitLatticePairing 𝔭).pair (graph A ν b G G') (δ • info A G) := by
  obtain ⟨g, eq⟩ := hE.exists_smul_eq hG
  obtain rfl : g • E = G := congrArg (Prod.fst ∘ ·) eq
  obtain rfl : g • E' = G' := congrArg (Prod.snd ∘ ·) eq
  rw [← limitLatticePairing_localPerm_smul 𝔭 g, smul_comm, smul_info g hE.fst.isLocal, graph,
    smul_digitPoint]
  rfl

variable (hν : 0 < ν) {E E' : SampleSpace → Unit → ZMod (P.p ^ L)}
include hν

theorem stack_box (hE : Uniform E) : stack A P.p ν (diag F L (boxRep one ∘ E)) = info A E :=
  (stack_diag A hν (uniformMod_boxRep one hE hE.isLocal.independent_unit)).2.trans
    ((isWindowSum P L hν).digitPoint_eq_info (C := integerSplittingHoms F) one hE)

theorem doubling (hE : Uniform (pair E E')) {s : 𝓞 F} (hs : 1 ≤ P.ideal.ord (s : F)) (δ : ℝ≥0) (m : ℕ) :
    2 ^ m * (limitLatticePairing P.ideal).pair (graph A ν (teich P.p L s) E E') (δ • info A E) ≤
      (limitLatticePairing P.ideal).pair (graph A ν (teich P.p L (s ^ 2 ^ m)) E E')
        ((2 ^ m * δ) • info A E) := by
  obtain ⟨G, hG, indep⟩ := hE.isLocal.exists_uniform_independent (α := Unit → ZMod (P.p ^ L))
  induction m with
  | zero => simp
  | succ m ih =>
    have mem : teich P.p L (s ^ 2 ^ m) ∈ deep P ν L ν := AddSubgroup.subset_closure ⟨_, fun _ => by
      have one : (1 : ℝ) ≤ P.ideal.ord ((s ^ 2 ^ m : 𝓞 F) : F) := by
        simpa using one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := m) one_le_two)
          (mod_cast hs : (1 : ℝ) ≤ P.ideal.ord (s : F))
      grw [← one, ← one_le_pow₀ (frob P Unit).one_lt_cast.le]
      simp, rfl⟩
    have step := composition (A := A) hν (localPairing P) hν.ne' mem mem
      (uniformMod_boxRep one hE.fst hE.fst.isLocal.independent_unit)
      ((uniformMod_boxRep one hG indep).mono dvd_rfl (.comp_left .rfl (Prod.map (boxRep one) (boxRep one))))
      (hE.snd.isLocal.comp (boxRep one)) (2 ^ m * δ) (2 ^ m * δ)
    rw [stack_box hν hE.fst, stack_box hν hG] at step
    have first := pair_graph_congr (A := A) (ν := ν) P.ideal (teich P.p L (s ^ 2 ^ m)) (2 ^ m * δ) hE
      (uniform_pair_iff.2 ⟨hE.fst, hG, indep.of_pair_left.symm⟩)
    have second := pair_graph_congr (A := A) (ν := ν) P.ideal (teich P.p L (s ^ 2 ^ m)) (2 ^ m * δ) hE
      (uniform_pair_iff.2 ⟨hG, hE.snd, indep.of_pair_right⟩)
    rw [show teich P.p L (s ^ 2 ^ (m + 1)) = teich P.p L (s ^ 2 ^ m) * teich P.p L (s ^ 2 ^ m) by
      funext j; simp only [teich, Pi.mul_apply]; ring,
      show 2 ^ (m + 1) * δ = 2 ^ m * δ + 2 ^ m * δ by ring]
    exact le_trans (le_of_eq (by ring)) ((add_le_add (ih.trans first.le) (ih.trans second.le)).trans step)

end Boxes

end FontaineMazurTheory.Witt
