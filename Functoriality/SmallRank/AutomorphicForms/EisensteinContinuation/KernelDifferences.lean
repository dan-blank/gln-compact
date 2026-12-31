import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.IteratedDifferences
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.AdelicCoverTopology
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticBasic
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.BlockAlgebra
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.UnipotentCocompactness
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.OrbitIntegralVanishing
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.K
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover E4 EisensteinContinuation.C EisensteinContinuation.D
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {f : AdelicMetaplecticGroup C M → ℂ}
abbrev Mx (F : Type) [Field F] (n : ℕ) := InfinitePlace F → Fin n ⊕ Fin n → Fin n ⊕ Fin n → ℝ
def mat (g : GA F S0 n) : Mx F n := fun w i j => (g.1.1 w).val i j
theorem mat_cont : Continuous (mat : GA F S0 n → _) :=
  continuous_pi fun w => continuous_pi fun i => continuous_pi fun j =>
    (continuous_subtype_val.comp (by fun_prop)).matrix_elem i j
def mm (A B : Mx F n) : Mx F n := fun w => (of (A w) * of (B w) : Matrix _ _ ℝ)
theorem mat_mul (g g' : GA F S0 n) : mat (g * g') = mm (mat g) (mat g') := rfl
theorem norm_matrixMul_le (A B : Mx F n) : ‖mm A B‖ ≤ 2 * n * (‖A‖ * ‖B‖) :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => (mnorm_mul_le (of (A w)) (of (B w))).trans (by
    rw [show (Fintype.card (Fin n ⊕ Fin n) : ℝ) = 2 * n by simp [two_mul]]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_le_pi_norm A w) (norm_le_pi_norm B w)
      (mnorm_nonneg' _) (norm_nonneg _)) (by positivity))
theorem matrixMul_sub_left (A A' B : Mx F n) : mm (A - A') B = mm A B - mm A' B :=
  funext fun w => Matrix.sub_mul (of (A w)) (of (A' w)) (of (B w))
theorem mm_sub_right (A B B' : Mx F n) : mm A (B - B') = mm A B - mm A B' :=
  funext fun w => Matrix.mul_sub (of (A w)) (of (B w)) (of (B' w))
def lm (A : Mx F n) : Mx F n →L[ℝ] Mx F n := LinearMap.mkContinuous
  { toFun := mm A
    map_add' := fun B B' => funext fun w => Matrix.mul_add (of (A w)) (of (B w)) (of (B' w))
    map_smul' := fun c B => funext fun w => Matrix.mul_smul (of (A w)) c (of (B w)) } (2 * n * ‖A‖)
  fun B => (norm_matrixMul_le A B).trans_eq (mul_assoc _ _ _).symm
theorem lm_norm (A : Mx F n) : ‖lm A‖ ≤ 2 * n * ‖A‖ := LinearMap.mkContinuous_norm_le _ (by positivity) _
def dv (g : GA F S0 n) : ℝ := ‖mat g - mat (1 : GA F S0 n)‖
theorem dv_conj_le (c g : GA F S0 n) : dv (c⁻¹ * g * c) ≤ 2 * n * (2 * n * (‖mat c⁻¹‖ * dv g) * ‖mat c‖) := by
  have : mat (c⁻¹ * g * c) - mat (1 : GA F S0 n) = mm (mm (mat c⁻¹) (mat g - mat (1 : GA F S0 n))) (mat c) := by
    rw [mm_sub_right, matrixMul_sub_left, ← mat_mul, ← mat_mul, ← mat_mul, ← mat_mul]; simp
  rw [dv, this]
  exact (norm_matrixMul_le _ _).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_matrixMul_le _ _) (norm_nonneg _))
    (by positivity))
theorem st_mat (g x : GA F S0 n) : st (lm (mat g - mat (1 : GA F S0 n))) (mat x) = mat (g * x) := by
  show mat x + mm _ _ = _
  rw [matrixMul_sub_left, ← mat_mul, ← mat_mul, one_mul]; abel
theorem ev_lev {h : AdelicMetaplecticGroup C M → ℂ} (hh : GenFn C M h) :
    ∀ᶠ y in 𝓝 (1 : AdelicMetaplecticGroup C M), ∀ x, h (x * y) = h (x * ((y.1.1, 1), 1)) := by
  obtain ⟨-, a2, J0, J, a3, a4, a5, a6⟩ := hh
  have h0 : ∀ᶠ k : ∀ v, (C.fin v).G in 𝓝 1, ∀ v, ∃ j ∈ J0 v, k v = (C.fin v).s j :=
    eventually_all.2 fun v => by
      obtain ⟨m, -, hm⟩ := exists_Kvc (C.fin v) (p := (· ∈ J0 v)) ((a3 v).mem_nhds (one_mem _))
      refine ((continuous_apply v).tendsto' 1 1 rfl).eventually
        (p := fun y => ∃ j ∈ J0 v, y = (C.fin v).s j) ?_
      filter_upwards [(basisL (C.fin v)).mem_of_mem (i := m) trivial] with y hy
      obtain ⟨j, a, b⟩ := (mem_liftedCongruenceSubgroup_iff _).1 hy
      exact ⟨j, hm j a, b⟩
  have h1 : ∀ᶠ k : Ghf M in 𝓝 1, ∀ v, ∃ j ∈ J v, k.1.2 v = (M v).s j := by
    obtain ⟨m, hm⟩ := choose_m (p := fun v k => ∀ j : (M v).K', j.1 ∈ Kvc n v.1 k → j ∈ J v)
      (fun v => (exists_Kvc (M v) (p := (· ∈ J v)) ((a4 v).mem_nhds (one_mem _))).imp fun _ h => h.2)
      (a5.mono fun v h j _ => by simp [h])
    filter_upwards [basisF.mem_of_mem (i := m) trivial] with y hy v
    obtain ⟨j, a, b⟩ := (mem_liftedCongruenceSubgroup_iff _).1 (hy v)
    exact ⟨j, hm v j a, b⟩
  filter_upwards [((continuous_snd.comp continuous_fst).tendsto' (1 : AdelicMetaplecticGroup C M) 1 rfl).eventually h0,
    (continuous_snd.tendsto' (1 : AdelicMetaplecticGroup C M) 1 rfl).eventually h1] with y b c x
  rw [← congrFun (a6 ((1, y.1.2), y.2) rfl b c) (x * ((y.1.1, 1), 1)), rt]
  congr 1
  ext : 2 <;> simp
theorem chart {h : AdelicMetaplecticGroup C M → ℂ} (hh : IsTest f h) (x : AdelicMetaplecticGroup C M) : ∃ a : Mx F n → ℂ, ContDiff ℝ (⊤ : ℕ∞) a ∧
    ∀ᶠ y in 𝓝 (1 : AdelicMetaplecticGroup C M), h (x * y) = a (mat (prH C M y)) := by
  obtain ⟨a, h1, h2⟩ := hh.2.2.1 x
  refine ⟨a, h1, ?_⟩
  filter_upwards [ev_lev hh.1, ((continuous_fst.comp continuous_fst).tendsto' (1 : AdelicMetaplecticGroup C M) 1 rfl).eventually h2]
    with y b c
  rw [b x]; exact c
theorem conj_ev {K : Set (GA F S0 n)} (hK : IsCompact K) {W : Set (AdelicMetaplecticGroup C M)} (hW : W ∈ 𝓝 1) :
    ∀ᶠ y in 𝓝 (1 : AdelicMetaplecticGroup C M), ∀ k, prH C M k ∈ K → k⁻¹ * y⁻¹ * k ∈ W := by
  have inv : ∀ (t x y : AdelicMetaplecticGroup C M), prH C M x = prH C M y → x⁻¹ * t⁻¹ * x = y⁻¹ * t⁻¹ * y := fun t x y e => by
    obtain ⟨z, s, hz, rfl⟩ := lift_eq e
    rw [_root_.mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc t⁻¹, ker_comm hz.1 t⁻¹]; group
  have c := desc (Φ := fun (t x : AdelicMetaplecticGroup C M) => x⁻¹ * t⁻¹ * x) (by fun_prop) inv
  have := hK.eventually_forall_of_forall_eventually (x₀ := (1 : AdelicMetaplecticGroup C M))
    (P := fun t g => (liftH C M g)⁻¹ * t⁻¹ * liftH C M g ∈ W) fun g _ =>
      c.continuousAt.eventually (by simpa [-nhds_discrete] using hW)
  filter_upwards [this] with y hy k hk
  rw [inv y k _ (metaplecticProjection_lift _).symm]; exact hy _ hk
theorem near {θ : AdelicMetaplecticGroup C M → ℂ} (hθ : GenFn C M θ) (θ1 : θ 1 = 1) {W : Set (AdelicMetaplecticGroup C M)} (hW : W ∈ 𝓝 1) :
    ∀ᶠ g in 𝓝 (1 : GA F S0 n), ∀ y, prH C M y = g → θ y = 1 → ∃ y' ∈ W, ∃ z, IsKernelSign C M z 1 ∧ y = z * y' := by
  have h1 : ∀ᶠ y in 𝓝 (1 : AdelicMetaplecticGroup C M), 0 < (θ y).re :=
    continuousAt_const.eventually_lt (Complex.continuous_re.comp (genFn_cont hθ)).continuousAt (by simp [θ1])
  have := isOpenQuotientMap_adelicProj.isOpenMap.image_mem_nhds (inter_mem hW h1)
  rw [metaplecticProjection_one] at this
  filter_upwards [this] with g ⟨y', ⟨a, b⟩, e0⟩ y e hy
  obtain ⟨z, s, hz, rfl⟩ := lift_eq (e.trans e0.symm)
  refine ⟨y', a, z, ?_, rfl⟩
  rw [(GenFn.gen hθ).isZ _ _ _ hz] at hy
  rcases mul_self_eq_one_iff.1 (isKernelSign_mul_self hz) with rfl | rfl
  · exact hz
  · have : θ y' = -1 := by linear_combination -hy
    have b' : 0 < (θ y').re := b
    rw [this] at b'; norm_num at b'
end EisensteinContinuation.K
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.K
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover EisensteinContinuation.C IteratedFiniteDifferences
section ring
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}
def β0 (c : Fin n) : Blocks n := ConstantTermBlocks.SymplecticTransfer.Blocks.triv (Nat.one_le_of_lt c.2)
theorem reg_iff {c a b : Fin n} : Reg (β0 c) c a b ↔ a ≤ c ∧ c < b := ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
def sz (c : Fin n) (Y : Matrix (Fin n) (Fin n) A) : Sym n A :=
  ⟨of fun a b => if a ≤ c ∨ b ≤ c then Y (min a b) (max a b) else 0, by
    ext a b; simp only [transpose_apply, of_apply, or_comm, min_comm, max_comm]⟩
def unipotentChartElement (c : Fin n) (X Y : Matrix (Fin n) (Fin n) A) : Sp n A := mS (uX (β0 c) c X) * nS (sz c Y)
theorem mS_uX_mem_unipotentRadicalSp (c : Fin n) (X : Matrix (Fin n) (Fin n) A) :
    mS (uX (β0 c) c X) ∈ unipotentRadicalSp (maximalParabolicWeight n (c + 1)) A := mem_unipotentRadicalSp.2 (by
  rintro (a | a) (b | b) h
  · have : ¬ Reg (β0 c) c a b := fun r => by
      obtain ⟨r1, r2⟩ := reg_iff.1 r
      simp only [maximalParabolicWeight, Sum.elim_inl, Fin.le_def, Fin.lt_def] at h r1 r2
      split_ifs at h <;> omega
    simp [siegelLevi_val, val_blockUnipotent, blockMask_apply, this, one_apply]
  · simp [siegelLevi_val]
  · simp [siegelLevi_val]
  · have : ¬ Reg (β0 c) c b a := fun r => by
      obtain ⟨r1, r2⟩ := reg_iff.1 r
      simp only [maximalParabolicWeight, Sum.elim_inr, Fin.le_def, Fin.lt_def] at h r1 r2
      split_ifs at h <;> omega
    rw [siegelLevi_val, uX_inv_val_eq_one_sub]
    simp [blockMask_apply, this, one_apply])
theorem elm_mem_unipotentRadicalSp (c : Fin n) (X Y : Matrix (Fin n) (Fin n) A) : unipotentChartElement c X Y ∈ unipotentRadicalSp (maximalParabolicWeight n (c + 1)) A :=
  mul_mem (mS_uX_mem_unipotentRadicalSp c X) (mem_unipotentRadicalSp.2 (by
    rintro (a | a) (b | b) h
    · simp [siegelUnipotent_val, one_apply]
    · have : ¬ (a ≤ c ∨ b ≤ c) := fun r => by
        simp only [maximalParabolicWeight, Sum.elim_inr, Sum.elim_inl, Fin.le_def] at h r
        split_ifs at h <;> omega
      simp [siegelUnipotent_val, sz, this]
    · simp [siegelUnipotent_val]
    · simp [siegelUnipotent_val, one_apply]))
theorem spMap_elm (f : A →+* B) (c : Fin n) (X Y : Matrix (Fin n) (Fin n) A) :
    spMap f (unipotentChartElement c X Y) = unipotentChartElement c (X.map f) (Y.map f) := by
  rw [unipotentChartElement, spMap_mul, spMap_siegelLevi, spMap_siegelUnipotent, map_blockUnipotent, unipotentChartElement]
  congr 2
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  simp [sz, apply_ite f]
theorem exists_eq_elm_of_mem_unipotentRadicalSp (c : Fin n) {u : Sp n A} (hu : u ∈ unipotentRadicalSp (maximalParabolicWeight n (c + 1)) A) : ∃ X Y, u = unipotentChartElement c X Y := by
  obtain ⟨a, b, -, rfl⟩ := mem_borelRadical_iff_levi_mul_unipotent.1 (maximalParabolicRadical_le_borelRadical _ c.2 hu)
  have ea : a = uX (β0 c) c a.val := Units.ext (Matrix.ext fun i k => by
    rw [val_blockUnipotent, Matrix.add_apply, blockMask_apply]
    split_ifs with r
    · rw [one_apply_ne ((reg_iff.1 r).1.trans_lt (reg_iff.1 r).2).ne, zero_add]
    · have := mem_unipotentRadicalSp.1 hu (.inl i) (.inl k) (by
        simp only [reg_iff, Fin.le_def, Fin.lt_def] at r
        simp only [maximalParabolicWeight, Sum.elim_inl]; split_ifs <;> omega)
      rw [siegelLevi_mul_siegelUnipotent_val] at this
      simpa [one_apply] using this)
  have hb : nS b ∈ unipotentRadicalSp (maximalParabolicWeight n (c + 1)) A := by
    have := mul_mem (inv_mem (mS_uX_mem_unipotentRadicalSp c a.val)) hu
    rwa [← ea, inv_mul_cancel_left] at this
  refine ⟨a.val, b.1, ?_⟩
  rw [unipotentChartElement, ← ea]
  congr 2
  refine Subtype.ext (Matrix.ext fun i k => ?_)
  simp only [sz, of_apply]
  split_ifs with r
  · rcases le_total i k with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; exact congrFun (congrFun b.2 k) i
  · have := mem_unipotentRadicalSp.1 hb (.inl i) (.inr k) (by
      simp only [Fin.le_def] at r
      simp only [maximalParabolicWeight, Sum.elim_inl, Sum.elim_inr]; split_ifs <;> omega)
    simpa [siegelUnipotent_val] using this
theorem continuous_elm [TopologicalSpace A] [IsTopologicalRing A] (c : Fin n) {T : Type} [TopologicalSpace T]
    {X Y : T → Matrix (Fin n) (Fin n) A} (hX : Continuous X) (hY : Continuous Y) :
    Continuous fun t => unipotentChartElement c (X t) (Y t) :=
  (continuous_siegelLevi₂.comp (continuous_blockUnipotent₃.comp hX)).mul (continuous_siegelUnipotent.comp (Continuous.subtype_mk (continuous_matrix fun a b => by
    simp only [of_apply]; split_ifs
    exacts [hY.matrix_elem _ _, continuous_const]) _))
end ring
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
def reP (g : GA F S0 n) : GA F S0 n := ((g.1.1, 1), 1)
def fiP (g : GA F S0 n) : GA F S0 n := ((1, g.1.2), g.2)
theorem realPart_mul_finitePart (g : GA F S0 n) : reP g * fiP g = g := by simp [reP, fiP]
theorem finitePart_mul₂ (g g' : GA F S0 n) : fiP (g * g') = fiP g * fiP g' := by simp [fiP]
theorem finitePart_inv (g : GA F S0 n) : fiP g⁻¹ = (fiP g)⁻¹ := by simp [fiP]
theorem continuous_finitePart : Continuous (fiP : GA F S0 n → _) := by unfold fiP; fun_prop
theorem continuous_realPart₂ : Continuous (reP : GA F S0 n → _) := by unfold reP; fun_prop
theorem realPart_mem_adelicRadical {wt} {g : GA F S0 n} (h : g ∈ adelicUnipotentRadicalSp S0 wt) : reP g ∈ adelicUnipotentRadicalSp S0 wt :=
  mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨(mem_adelicRadicalSp_iff_unipotentRadicalSp.1 h).1, fun _ => one_mem _, one_mem _⟩
theorem finitePart_mem_adelicRadical {wt} {g : GA F S0 n} (h : g ∈ adelicUnipotentRadicalSp S0 wt) : fiP g ∈ adelicUnipotentRadicalSp S0 wt :=
  mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun _ => one_mem _, (mem_adelicRadicalSp_iff_unipotentRadicalSp.1 h).2⟩
theorem approx_pi {ι : Type} [Fintype ι] (X : ι → AA F S0) {U : Set (ι → AA F S0)} (hU : U ∈ 𝓝 X) :
    ∃ q : ι → F, ∃ Y ∈ U, ∀ p, adeleFinitePart (Y p) = adeleFinitePart (toAdeles S0 (q p)) := by
  have : (fun Z => X - Z) ⁻¹' U ∈ 𝓝 (0 : ι → AA F S0) :=
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (by simpa using hU)
  rw [nhds_pi] at this
  obtain ⟨I, N, hN, hI⟩ := Filter.mem_pi'.1 this
  choose q hq using fun p => approx_fin (hN p) (X p)
  refine ⟨q, _, hI (a := fun p => adeleFinitePart (X p - toAdeles S0 (q p))) fun p _ => hq p, fun p => ?_⟩
  simp [adeleFinitePart]
theorem dense_N (c : Fin n) {u : GA F S0 n} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n (c + 1))) {W : Set (GA F S0 n)}
    (hW : W ∈ 𝓝 1) : ∃ η ∈ unipotentRadicalSp (maximalParabolicWeight n (c + 1)) F, fiP ((ιG S0 η)⁻¹ * u) ∈ W := by
  obtain ⟨-, h2, h3⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hu
  choose X2 Y2 e2 using fun v => exists_eq_elm_of_mem_unipotentRadicalSp c (h2 v)
  obtain ⟨X3, Y3, e3⟩ := exists_eq_elm_of_mem_unipotentRadicalSp c h3
  let Ψ : (Bool × Fin n × Fin n → AA F S0) → GA F S0 n := fun Z =>
    ((1, fun v => unipotentChartElement c (of fun a b => (Z (true, a, b)).1.2 v) (of fun a b => (Z (false, a, b)).1.2 v)),
      unipotentChartElement c (of fun a b => (Z (true, a, b)).2) (of fun a b => (Z (false, a, b)).2))
  have hc : Continuous Ψ := (continuous_const.prodMk (continuous_pi fun v => continuous_elm c
    (continuous_matrix fun a b => by simp only [of_apply]; fun_prop)
    (continuous_matrix fun a b => by simp only [of_apply]; fun_prop))).prodMk (continuous_elm c
    (continuous_matrix fun a b => by simp only [of_apply]; fun_prop)
    (continuous_matrix fun a b => by simp only [of_apply]; fun_prop))
  let Z : Bool × Fin n × Fin n → AA F S0 := fun p =>
    ((0, fun v => (bif p.1 then X2 v else Y2 v) p.2.1 p.2.2), (bif p.1 then X3 else Y3) p.2.1 p.2.2)
  have eZ : Ψ Z = fiP u := Prod.ext (Prod.ext rfl (funext fun v => (e2 v).symm)) e3.symm
  obtain ⟨q, Y, hY, hq⟩ := approx_pi Z (U := {Y | (Ψ Y)⁻¹ * fiP u ∈ W})
    ((hc.inv.mul continuous_const).continuousAt.preimage_mem_nhds (by simpa [eZ] using hW))
  refine ⟨unipotentChartElement c (of fun a b => q (true, a, b)) (of fun a b => q (false, a, b)), elm_mem_unipotentRadicalSp _ _ _, ?_⟩
  have : Ψ Y = fiP (ιG S0 (unipotentChartElement c (of fun a b => q (true, a, b)) (of fun a b => q (false, a, b)))) := by
    have a1 : ∀ p v, (Y p).1.2 v = toV v.1 (q p) := fun p v => congrArg (fun x : AA F S0 => x.1.2 v) (hq p)
    have a2 : ∀ p, (Y p).2 = toFiniteAdelesAway F S0 (q p) := fun p => congrArg (fun x : AA F S0 => x.2) (hq p)
    refine Prod.ext (Prod.ext rfl (funext fun v => ?_)) ?_
    · refine Eq.trans ?_ (spMap_elm (toV v.1) c _ _).symm
      simp only [Ψ, a1]; rfl
    · refine Eq.trans ?_ (spMap_elm (toFiniteAdelesAway F S0) c _ _).symm
      simp only [Ψ, a2]; rfl
  rw [finitePart_mul₂, finitePart_inv, ← this]; exact hY
theorem reduce_N (c : Fin n) {K W : Set (GA F S0 n)} (hK : IsCompact K) (hKN : K ⊆ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n (c + 1)))
    (hW : W ∈ 𝓝 1) : ∃ S : Set (GA F S0 n), IsCompact S ∧ (∀ Y ∈ S, Y ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n (c + 1)) ∧ fiP Y = 1) ∧
      ∀ u ∈ K, ∃ η ∈ unipotentRadicalSp (maximalParabolicWeight n (c + 1)) F, ∃ Y ∈ S, ∃ w ∈ W, w ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n (c + 1)) ∧ w.1.1 = 1 ∧
        u = ιG S0 η * Y * w := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun η : unipotentRadicalSp (maximalParabolicWeight n (c + 1)) F => {u | fiP ((ιG S0 η.1)⁻¹ * u) ∈ interior W})
    (fun η => isOpen_interior.preimage (continuous_finitePart.comp (continuous_const_mul _))) fun u hu => by
      obtain ⟨η, h1, h2⟩ := dense_N c (hKN hu) (interior_mem_nhds.2 hW)
      exact Set.mem_iUnion.2 ⟨⟨η, h1⟩, h2⟩
  refine ⟨⋃ η ∈ t, (fun u => reP ((ιG S0 η.1)⁻¹ * u)) '' K,
    t.isCompact_biUnion fun η _ => hK.image (continuous_realPart₂.comp (continuous_const_mul _)), fun Y hY => ?_, fun u hu => ?_⟩
  · obtain ⟨η, -, u, hu, rfl⟩ := Set.mem_iUnion₂.1 hY
    exact ⟨realPart_mem_adelicRadical (mul_mem (inv_mem (rationalEmbedding_mem_adelicUnipotentRadicalSp.2 η.2)) (hKN hu)), rfl⟩
  · obtain ⟨η, h1, h2⟩ := Set.mem_iUnion₂.1 (ht hu)
    exact ⟨η.1, η.2, _, Set.mem_iUnion₂.2 ⟨η, h1, u, hu, rfl⟩, _, interior_subset h2,
      finitePart_mem_adelicRadical (mul_mem (inv_mem (rationalEmbedding_mem_adelicUnipotentRadicalSp.2 η.2)) (hKN hu)), rfl, by rw [mul_assoc, realPart_mul_finitePart]; simp⟩
section nm
variable {A : Type} [CommRing A]
theorem diag_inv {ι : Type} [Fintype ι] [DecidableEq ι] {b : GL ι A} (h : b.val.IsDiag) : (b⁻¹).val.IsDiag := by
  intro i k hik
  have e : ∀ i k, ((b⁻¹).val * b.val) i k = (b⁻¹).val i k * b.val k k := fun i k => by
    rw [Matrix.mul_apply, Finset.sum_eq_single k (fun l _ hl => by rw [h hl, mul_zero]) (by simp)]
  have h1 := e i k
  have h2 := e k k
  rw [b.inv_mul] at h1 h2
  rw [one_apply_ne hik] at h1
  rw [one_apply_eq] at h2
  linear_combination (b⁻¹).val i k * h2 - (b⁻¹).val k k * h1
theorem conj_diag {wt} {b : GL (Fin n) A} (h : b.val.IsDiag) {u : Sp n A} (hu : u ∈ unipotentRadicalSp wt A) :
    (mS b)⁻¹ * u * mS b ∈ unipotentRadicalSp wt A := by
  have k : ∀ b : GL (Fin n) A, b.val.IsDiag → ∀ x y, wt x < wt y → (mS b).val x y = 0 := fun b h x y hxy => by
    have : x ≠ y := fun e => by simp [e] at hxy
    rcases x with x | x <;> rcases y with y | y
    · exact h fun e => this (congrArg _ e)
    · rfl
    · rfl
    · exact diag_inv h fun e => this (congrArg _ e.symm)
  exact mem_unipotentRadicalSp.2 (ConstantTermBlocks.SymplecticTransfer.Rad.conj_par (mem_unipotentRadicalSp.1 hu) (k b h) (by rw [← siegelLevi_inv]; exact k _ (diag_inv h))
    (congrArg Subtype.val (inv_mul_cancel (mS b))))
theorem conj_B {j} {x u : Sp n A} (hx : x ∈ unipotentRadicalSp (wtB n) A) (hu : u ∈ unipotentRadicalSp (maximalParabolicWeight n j) A) :
    x⁻¹ * u * x ∈ unipotentRadicalSp (maximalParabolicWeight n j) A := by
  have k : ∀ x ∈ unipotentRadicalSp (wtB n) A, ∀ a b, maximalParabolicWeight n j a < maximalParabolicWeight n j b → x.val a b = 0 := fun x hx a b h => by
    rw [mem_unipotentRadicalSp.1 hx a b, one_apply_ne fun e => by simp [e] at h]
    rcases a with a | a <;> rcases b with b | b <;> have := a.2 <;> have := b.2 <;>
      simp only [maximalParabolicWeight, wtB, Sum.elim_inl, Sum.elim_inr] at h ⊢ <;> split_ifs at h <;> omega
  exact mem_unipotentRadicalSp.2 (ConstantTermBlocks.SymplecticTransfer.Rad.conj_par (mem_unipotentRadicalSp.1 hu) (k x hx) (k _ (inv_mem hx))
    (congrArg Subtype.val (inv_mul_cancel x)))
end nm
theorem diagonal_levi_conj_mem_adelicRadical {wt} {b : AdelicGL F S0 (Fin n)} (h1 : b.1.val.IsDiag) (h2 : b.2.val.IsDiag) {u : GA F S0 n}
    (hu : u ∈ adelicUnipotentRadicalSp S0 wt) : (mA b)⁻¹ * u * mA b ∈ adelicUnipotentRadicalSp S0 wt :=
  let ⟨a1, a2, a3⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hu
  mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun w => conj_diag (h1.map (map_zero _)) (a1 w), fun w => conj_diag (h1.map (map_zero _)) (a2 w),
    conj_diag h2 a3⟩
theorem conj_Ω {Ω : Set (GA F S0 n)} (hΩ : IsΩ Ω) {ω} (hω : ω ∈ Ω) {j u} (hu : u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j)) :
    ω⁻¹ * u * ω ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n j) := by
  obtain ⟨x, hx, b, h1, h2, rfl⟩ := hΩ.2 ω hω
  obtain ⟨a1, a2, a3⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hu
  obtain ⟨b1, b2, b3⟩ := mem_adelicRadicalSp_iff_unipotentRadicalSp.1 hx
  have := diagonal_levi_conj_mem_adelicRadical h1 h2 (u := x⁻¹ * u * x) (mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun w => conj_B (b1 w) (a1 w),
    fun w => conj_B (b2 w) (a2 w), conj_B b3 a3⟩)
  simpa [mul_assoc] using this
end EisensteinContinuation.K
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.K
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover EisensteinContinuation.C IteratedFiniteDifferences
section comb
variable {n : ℕ} {τ : Fin n → ℝ}
theorem τx_fin (i : Fin n) : τx τ i = τ i := by simp [τx]
theorem chain {lo hi : ℝ} (h : ∀ i, i + 1 < n → lo ≤ τx τ i - τx τ (i + 1) ∧ τx τ i - τx τ (i + 1) ≤ hi) (d : ℕ) :
    ∀ i, i + d < n → d * lo ≤ τx τ i - τx τ (i + d) ∧ τx τ i - τx τ (i + d) ≤ d * hi := by
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    intro i hi'
    have h1 := ih i (by omega)
    have h2 := h (i + d) (by omega)
    rw [← add_assoc]; push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
theorem chain' {s hi : ℝ} (hs : s ≤ 0) (h : ∀ i, i + 1 < n → s ≤ τx τ i - τx τ (i + 1) ∧ τx τ i - τx τ (i + 1) ≤ hi)
    {i k : ℕ} (hik : i ≤ k) (hk : k < n) : n * s ≤ τx τ i - τx τ k := by
  have := (chain h (k - i) i (by omega)).1
  rw [show i + (k - i) = k by omega] at this
  have h2 : ((k - i : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : k - i ≤ n)
  nlinarith
def lam (τ : Fin n → ℝ) : Fin n ⊕ Fin n → ℝ := Sum.elim τ fun i => -τ i
variable {t a : ℝ} {j : MaximalParabolicIndex n}
theorem roots (ht : 0 < t) (h : ∀ i : MaximalParabolicIndex n, t ≤ root τ i.1 ∧ root τ i.1 ≤ a) (hn : 1 ≤ n) :
    (∀ i, i + 1 < n → Real.log t ≤ τx τ i - τx τ (i + 1) ∧ τx τ i - τx τ (i + 1) ≤ Real.log a) ∧
      Real.log t ≤ 2 * τx τ (n - 1) ∧ 2 * τx τ (n - 1) ≤ Real.log a := by
  have k : ∀ x, t ≤ Real.exp x ∧ Real.exp x ≤ a → Real.log t ≤ x ∧ x ≤ Real.log a := fun x h =>
    ⟨(Real.log_le_iff_le_exp ht).2 h.1, (Real.le_log_iff_exp_le ((Real.exp_pos x).trans_le h.2)).2 h.2⟩
  refine ⟨fun i hi => k _ ?_, k _ ?_⟩
  · simpa [root, hi] using h ⟨i + 1, by omega, by omega⟩
  · simpa [root] using h ⟨n, hn, le_rfl⟩
theorem gap (ht : 0 < t) (h : ∀ i : MaximalParabolicIndex n, t ≤ root τ i.1 ∧ root τ i.1 ≤ a) (ha : a = root τ j.1)
    {x y : Fin n ⊕ Fin n} (hxy : maximalParabolicWeight n j.1 y < maximalParabolicWeight n j.1 x) :
    Real.log a - 4 * n * |Real.log t| - |Real.log t| ≤ lam τ x - lam τ y := by
  obtain ⟨j, j1, j2⟩ := j
  obtain ⟨r1, r2, r3⟩ := roots ht h (j1.trans j2)
  have s0 := neg_abs_le (Real.log t)
  have s1 := abs_nonneg (Real.log t)
  have c := fun {i k} => chain' (i := i) (k := k) (neg_nonpos.2 s1) fun i hi => ⟨s0.trans (r1 i hi).1, (r1 i hi).2⟩
  have n0 : (0 : ℝ) ≤ n * |Real.log t| := by positivity
  have A : ∀ i k : Fin n, (i : ℕ) < j → j ≤ k → Real.log a - 2 * n * |Real.log t| ≤ τ i - τ k := fun i k h1 h2 => by
    have e : Real.log a = τx τ (j - 1) - τx τ j := by
      rw [ha, root, if_pos (h2.trans_lt k.2), Real.log_exp]
    have a1 := c (show (i : ℕ) ≤ j - 1 by omega) (by omega)
    have a2 := c h2 k.2
    rw [τx_fin] at a1 a2
    linarith
  have B : ∀ i k : Fin n, (i : ℕ) < j → Real.log a - 4 * n * |Real.log t| - |Real.log t| ≤ τ i + τ k :=
    fun i k h1 => by
    have a2 := c (show (k : ℕ) ≤ n - 1 by omega) (by omega)
    rw [τx_fin] at a2
    rcases j2.lt_or_eq with hj | hj
    · have := A i ⟨n - 1, by omega⟩ h1 (by simp only; omega)
      rw [← τx_fin (τ := τ) ⟨n - 1, _⟩] at this
      simp only at this
      linarith
    · have e : Real.log a = 2 * τx τ (n - 1) := by
        rw [ha, root, if_neg (by simp only; omega), Real.log_exp]; simp only [hj]
      have a1 := c (show (i : ℕ) ≤ n - 1 by omega) (by omega)
      rw [τx_fin] at a1
      linarith
  rcases x with x | x <;> rcases y with y | y <;> simp only [maximalParabolicWeight, lam, Sum.elim_inl, Sum.elim_inr] at hxy ⊢
  · have := A x y (by split_ifs at hxy <;> omega) (by split_ifs at hxy <;> omega); linarith
  · by_cases hx : (x : ℕ) < j
    · have := B x y hx; linarith
    · have := B y x (by split_ifs at hxy <;> omega); linarith
  · split_ifs at hxy <;> omega
  · have := A y x (by split_ifs at hxy <;> omega) (by split_ifs at hxy <;> omega); linarith
theorem lam_le (ht : 0 < t) (h : ∀ i : MaximalParabolicIndex n, t ≤ root τ i.1 ∧ root τ i.1 ≤ a) (x : Fin n ⊕ Fin n) :
    lam τ x ≤ (n + 1) * (|Real.log t| + |Real.log a|) := by
  have hn : 1 ≤ n := by rcases x with x | x <;> exact Nat.one_le_of_lt x.2
  obtain ⟨r1, r2, r3⟩ := roots ht h hn
  have s0 := neg_abs_le (Real.log t)
  have s1 := abs_nonneg (Real.log t)
  have s2 := le_abs_self (Real.log a)
  have s3 := abs_nonneg (Real.log a)
  have k : ∀ i : Fin n, |τ i| ≤ (n + 1) * (|Real.log t| + |Real.log a|) := fun i => by
    have := chain (lo := -|Real.log t|) (hi := |Real.log a|)
      (fun i hi => ⟨s0.trans (r1 i hi).1, (r1 i hi).2.trans s2⟩) (n - 1 - i) i (by omega)
    rw [show i + (n - 1 - i) = n - 1 by omega, τx_fin] at this
    have h2 : ((n - 1 - i : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : n - 1 - i ≤ n)
    have h3 := mul_le_mul_of_nonneg_right h2 s1
    have h4 := mul_le_mul_of_nonneg_right h2 s3
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact abs_le.2 ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  rcases x with x | x
  exacts [(abs_le.1 (k x)).2, neg_le.1 (abs_le.1 (k x)).1]
end comb
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {τ : Fin n → ℝ} {d : AdelicGL F S0 (Fin n)}
theorem ad_re (h : IsArchimedeanDiagonal τ d) (w) : ((mA d).1.1 w).val = diagonal fun x => Real.exp (lam τ x) := by
  show fromBlocks (d.1.val.map (evR w)) 0 0 ((d.1⁻¹).val.map (evR w))ᵀ = _
  rw [h.2, ad_inv h, diagonal_map (map_zero _), diagonal_map (map_zero _), diagonal_transpose, fromBlocks_diagonal]
  congr 1; funext x; rcases x with x | x <;> rfl
theorem ad_re' (h : IsArchimedeanDiagonal τ d) (w) : (((mA d)⁻¹).1.1 w).val = diagonal fun x => Real.exp (-lam τ x) := by
  have e : (((mA d)⁻¹).1.1 w).val * ((mA d).1.1 w).val = 1 := congrArg Subtype.val (inv_mul_cancel ((mA d).1.1 w))
  refine left_inv_eq_left_inv e ?_
  rw [ad_re h, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext x; simp [← Real.exp_add]
theorem finitePart_levi_eq_one_of_isArchimedeanDiagonal (h : IsArchimedeanDiagonal τ d) : fiP (mA d) = 1 := by
  refine Prod.ext (Prod.ext rfl (funext fun v => ?_)) (by simp [fiP, mA, h.1])
  have : GeneralLinearGroup.map (evS v) d.1 = 1 := Units.ext (by
    show d.1.val.map (evS v) = 1
    rw [h.2, diagonal_map (map_zero _)]; exact diagonal_one)
  simp [fiP, mA, this]
theorem ad_diag (h : IsArchimedeanDiagonal τ d) : d.1.val.IsDiag ∧ d.2.val.IsDiag :=
  ⟨h.2 ▸ isDiag_diagonal _, by rw [h.1]; exact isDiag_one⟩
theorem contract (h : IsArchimedeanDiagonal τ d) {wt} {Y : GA F S0 n} (hY : Y ∈ adelicUnipotentRadicalSp S0 wt) {s : ℝ}
    (hs : ∀ x y, wt y < wt x → s ≤ lam τ x - lam τ y) :
    dv ((mA d)⁻¹ * Y * mA d) ≤ Real.exp (-s) * ‖mat Y‖ := by
  have p : 0 ≤ Real.exp (-s) * ‖mat Y‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg p).2 fun w => (pi_norm_le_iff_of_nonneg p).2 fun x =>
    (pi_norm_le_iff_of_nonneg p).2 fun y => ?_
  show ‖((((mA d)⁻¹).1.1 w).val * (Y.1.1 w).val * ((mA d).1.1 w).val) x y - (1 : Matrix _ _ ℝ) x y‖ ≤ _
  rw [ad_re h, ad_re' h, mul_diagonal, diagonal_mul]
  by_cases hxy : wt y < wt x
  · rw [one_apply_ne (fun e => by simp [e] at hxy), sub_zero, mul_right_comm, ← Real.exp_add, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith [hs x y hxy])) ((norm_le_pi_norm (mat Y w x) y).trans
      ((norm_le_pi_norm (mat Y w) x).trans (norm_le_pi_norm (mat Y) w))) (norm_nonneg _) (Real.exp_pos _).le
  · rw [(mem_adelicRadicalSp_iff.1 hY).1 w x y (not_lt.1 hxy), one_apply]
    split_ifs with e
    · subst e; simpa [← Real.exp_add] using p
    · simpa using p
theorem real_near {W : Set (GA F S0 n)} (hW : W ∈ 𝓝 1) : ∃ δ > (0 : ℝ), ∀ g : GA F S0 n, fiP g = 1 →
    dv g⁻¹ ≤ δ → g ∈ W := by
  have e : IsInducing fun y : InfinitePlace F → Sp n ℝ => mat (((y, 1), 1) : GA F S0 n) :=
    (IsInducing.piMap fun _ : InfinitePlace F => (IsInducing.subtypeVal : IsInducing fun g : Sp n ℝ => g.val))
  have c : Continuous fun y : InfinitePlace F → Sp n ℝ => (((y, 1), 1) : GA F S0 n)⁻¹ := by fun_prop
  have := c.continuousAt (x := 1) |>.preimage_mem_nhds (t := W) (by
    show W ∈ 𝓝 (1 : GA F S0 n)⁻¹
    rwa [inv_one])
  rw [e.nhds_eq_comap, mem_comap] at this
  obtain ⟨U, hU, h⟩ := this
  obtain ⟨δ, d0, hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  refine ⟨δ, d0, fun g hg hd => ?_⟩
  have := h (a := g⁻¹.1.1) (hδ (by rw [mem_closedBall_iff_norm]; exact hd))
  have e2 : g = reP g := by rw [← realPart_mul_finitePart g, hg, mul_one]; rfl
  rw [e2]; simpa [reP] using this
theorem ad_ht [NeZero n] (h : IsArchimedeanDiagonal τ d) {H : ℝ} (hH : ∀ x, lam τ x ≤ H) :
    htA (mA d) ≤ Real.exp H ^ Fintype.card (InfinitePlace F) := by
  have f1 : ∀ v, (mA d).1.2 v = 1 := fun v => congrFun (congrArg (·.1.2) (finitePart_levi_eq_one_of_isArchimedeanDiagonal h)) v
  have f2 : (mA d).2 = 1 := congrArg (·.2) (finitePart_levi_eq_one_of_isArchimedeanDiagonal h)
  have o : ∀ v : Pl F, matrixEntrySupNorm ((1 : Sp n (Fv F v)).val) = 1 := fun v => mnorm_one
  simp only [htA, f1, f2, spMap_one, o, Finset.prod_const_one, finprod_one, mul_one]
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => mnorm_nonneg' _) fun w _ => ?_
  rw [ad_re h]
  refine (mnorm_le_iff (Real.exp_pos _).le).2 fun i j => ?_
  rw [diagonal_apply]; split_ifs
  · exact (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le (Real.exp_le_exp.2 (hH i))
  · simpa using (Real.exp_pos _).le
theorem sieg_ht [NeZero n] {K K' : Set (GA F S0 n)} (hK : IsCompact K) (hK' : IsCompact K') {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, ∃ c : ℕ, 0 ≤ B ∧ ∀ ω ∈ K, ∀ k ∈ K', ∀ τ d a, IsArchimedeanDiagonal τ d → (∀ i : MaximalParabolicIndex n, t ≤ root τ i.1 ∧ root τ i.1 ≤ a) →
      1 + htA (ω * mA d * k) ≤ B * a ^ c := by
  obtain ⟨C1, h1⟩ := htA_bdd hK
  obtain ⟨C2, h2⟩ := htA_bdd hK'
  set e := Fintype.card (InfinitePlace F)
  set N : ℝ := (2 * n) ^ e
  set c1 := Real.exp |Real.log t| * (1 + 1 / t ^ 2)
  refine ⟨(1 + N * (N * |C1|) * |C2|) * c1 ^ ((n + 1) * e), (n + 1) * e, by positivity,
    fun ω hω k hk τ d a hd hr => ?_⟩
  have ta : t ≤ a := let h := hr ⟨n, NeZero.pos n, le_rfl⟩; h.1.trans h.2
  have a0 := ht.trans_le ta
  have e1 : Real.exp |Real.log a| ≤ (1 + 1 / t ^ 2) * a := by
    have : a⁻¹ ≤ 1 / t ^ 2 * a := by
      rw [inv_le_iff_one_le_mul₀ a0, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith
    have p : 0 < 1 / t ^ 2 * a := by positivity
    rcases abs_choice (Real.log a) with h | h <;> rw [h]
    · rw [Real.exp_log a0]; nlinarith
    · rw [Real.exp_neg, Real.exp_log a0]; nlinarith
  set X := (c1 * a) ^ ((n + 1) * e)
  have e2 : Real.exp (|Real.log t| + |Real.log a|) ≤ c1 * a := by
    rw [Real.exp_add, mul_assoc]; exact mul_le_mul_of_nonneg_left e1 (Real.exp_pos _).le
  have X1 : 1 ≤ X := one_le_pow₀ ((Real.one_le_exp (by positivity)).trans e2)
  have e3 : htA (mA d) ≤ X := (ad_ht hd (lam_le ht hr)).trans (by
    rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; rfl, Real.exp_nat_mul, ← pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le e2 _)
  have e4 : htA (ω * mA d * k) ≤ N * (N * (|C1| * X) * |C2|) := (htA_mul _ _).trans (by
    have := (htA_mul ω (mA d)).trans (mul_le_mul_of_nonneg_left (mul_le_mul ((h1 ω hω).trans (le_abs_self _)) e3
      (htA_pos _).le (abs_nonneg _)) (by positivity))
    exact mul_le_mul_of_nonneg_left (mul_le_mul this ((h2 k hk).trans (le_abs_self _)) (htA_pos _).le
      (by positivity)) (by positivity))
  rw [mul_assoc (1 + _), ← mul_pow]
  show _ ≤ _ * X
  nlinarith
end EisensteinContinuation.K
end
end
