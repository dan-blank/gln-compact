import GaussianModel.RankTwo.SecondReduction.PascalLine.Defs
import GaussianModel.RankTwo.SecondReduction.PascalLine.Intrinsic.PointExpression
import GaussianModel.RankTwo.Planes.Polynomials.Frame
import GaussianModel.RankTwo.Planes.Matrices.Subspace
import GaussianModel.RankTwo.Planes.Matrices.Rank

noncomputable section
namespace RankTwoForms.Integers.Pascal.Intrinsic
open GaussianFoundations Maass Planes Filter Polynomial Matrix
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker

section
variable {K : Type} [Field K] (N : ℕ) (m b : K) (I J : ℕ → Prop)

def poly : (Fin N × Fin N → K) →ₗ[K] K[X][X] := Fintype.linearCombination K fun u => mon 0 0 0 u.1 u.2

open Classical in
def outside : Matrix (Fin N) (Fin N) K := .of fun u v => if I u then 0 else (taylor m (X ^ v.1)).coeff u

theorem coeff_cut (f : K[X]) (n k) : (f %ₘ X ^ n).coeff k = if k < n then f.coeff k else 0 := by
  split_ifs with l
  · simp [modByMonic_eq_sub_mul_div, coeff_X_pow_mul', l.not_ge]
  · exact coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt _ (monic_X_pow n)).trans_le (by simpa using l))

theorem outside_zero : outside N (0 : K) (fun _ => False) = 1 := by ext; simp [outside, one_apply, Fin.ext_iff]

theorem term_poly (c i j) : term 0 m b (poly N c) i j = ∑ u : Fin N × Fin N, (taylor m (X ^ u.1.1)).coeff i * (taylor b (X ^ u.2.1)).coeff j * c u := by
  simp only [term, poly, Fintype.linearCombination_apply, map_sum, finsetSum_coeff, LinearMap.map_smul_of_tower, coeff_smul, mon, map_zero, zero_mul,
    zero_add, sub_zero, taylor_mul, taylor_C, coeff_C_mul, taylor_X_pow, coeff_X_add_C_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [← C_mul, coeff_mul_C, coeff_X_add_C_pow]; ring

theorem ker_outside : LinearMap.ker (outside N m I ⊗ₖ outside N b J).mulVecLin = (terms 0 m b (I · ∨ J ·)).comap (poly N) := by
  ext c
  have e (u) : ((outside N m I ⊗ₖ outside N b J) *ᵥ c) u = 0 ↔ (term 0 m b (poly N c) u.1 u.2 ≠ 0 → I u.1 ∨ J u.2) := by
    by_cases I u.1 <;> by_cases J u.2 <;> simp [term_poly, mulVec, dotProduct, outside, *]
  have z (m : K) {i} (l : N ≤ i) (k : Fin N) : (taylor m (X ^ k.1)).coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by simp; omega)
  rw [LinearMap.mem_ker, Submodule.mem_comap, mem_terms, mulVecLin_apply, funext_iff]
  refine ⟨fun h i j => ?_, fun h u => (e u).2 (h _ _)⟩
  by_cases! l : N ≤ i
  · simp only [term_poly, z _ l]; simp
  by_cases! l' : N ≤ j
  · simp only [term_poly, z _ l']; simp
  exact (e (⟨i, l⟩, ⟨j, l'⟩)).1 (h _)

theorem blocks_le_range {d n} (p : 0 < d) (l : n * d ≤ N) : blocks d (0 : K) 0 0 (· < n ∧ · < n) ≤ LinearMap.range (poly N) := terms_le fun i j h => by
  simp only [Nat.div_lt_iff_lt_mul p] at h
  exact ⟨Pi.single (⟨i, by omega⟩, ⟨j, by omega⟩) 1, by simp [poly]⟩

end

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {M : Width τ} (F G : Frame W M)

variable (M) in
def plane : Space (M.mul M) (fun i => Fin (M i) × Fin (M i)) Unit :=
  ⟨fun _ u => ((), finProdFinEquiv u), .of_forall fun _ => (Prod.mk_right_injective _).comp finProdFinEquiv.injective⟩

theorem op_eq_act {ι : τ → Type} [∀ i, Fintype (ι i)] {A : Space M ι Unit} (e : ∀ i, Fin (M i) → ι i) (h : ∀ i p u, p = (A.emb i u).2 ↔ e i p = u) (a) :
    F.op A A a = F.act fun i => (a i).submatrix (e i) (e i) := by
  have : Space.part A A a () () = fun i => (a i).submatrix (e i) (e i) := by classical ext; simp [Space.part, Prod.ext_iff, h, ite_and]
  ext x; simp [Acts.op_apply, this]

theorem exists_product (d : Disjoint F.sites G.sites) : ∃ H : Frame W (M.mul M), ∀ a, Entries Adm a →
    (H.op (plane M) (plane M) fun i => a i ⊗ₖ 1) = F.act a ∧ (H.op (plane M) (plane M) fun i => 1 ⊗ₖ a i) = G.act a := by
  let e i : Fin (M.mul M i) ≃ Fin (M i) × Fin (M i) := finProdFinEquiv.symm
  let R := F.chart.tens G.chart (Finset.disjoint_coe.1 d)
  let R' := R.comap fun i => (e i).toEmbedding
  have tens {K : Type} [Field K] [NumberField K] (f : K →+* Qbar) {a b} (h : Adic.Admissible a) (h' : Adic.Admissible b) :
      (W.wide f).act (R'.kernel fun i => (a i ⊗ₖ b i).submatrix (e i) (e i)) = (W.wide f).act (F.chart.kernel a) * (W.wide f).act (G.chart.kernel b) :=
    .trans (congrArg _ (Chart.kernel_eq (R := R) (e ·) (fun _ _ _ _ _ => .rfl) (fun _ _ _ => rfl) (by simp))) ((W.wide f).act_tens _ _ _ h h')
  have one (F : Frame W M) {K : Type} [Field K] [NumberField K] (f : K →+* Qbar) : (W.wide f).act (F.chart.kernel fun _ => 1) = 1 := by
    simp [← F.act_eq f .one, F.act_one]
  obtain ⟨H, c⟩ := Frame.exists_of_chart W R' (by simpa [one] using tens (Rat.castHom _) .one .one)
  have k {K : Type} [Field K] [NumberField K] (f : K →+* Qbar) {a b} (h : Adic.Admissible a) (h' : Adic.Admissible b) {a' b' : ∀ i, Matrix _ _ Qbar}
      (p : ∀ᶠ i in τ.𝒰, a' i = (a i).map f) (q : ∀ᶠ i in τ.𝒰, b' i = (b i).map f) : (H.op (plane M) (plane M) fun i => a' i ⊗ₖ b' i) = F.act a' * G.act b' := by
    have m := (h.kronecker h').submatrix (e ·) (e ·)
    rw [← F.act_congr (.of_admissible f h) (p.mono fun _ => Eq.symm), ← G.act_congr (.of_admissible f h') (q.mono fun _ => Eq.symm), F.act_eq f h,
      G.act_eq f h', ← tens f h h', ← c, ← H.act_eq f m, op_eq_act H (e ·) fun i _ _ => (e i).eq_symm_apply]
    exact .symm (H.act_congr (.of_admissible f m) ((p.and q).mono fun i h => by ext; simp [h]))
  refine ⟨H, fun a h => ?_⟩
  obtain ⟨K, _, _, f, b, m, p⟩ := h.exists_admissible
  rw [k f m .one p (by simp), k f .one m (by simp) p, F.act_one, G.act_one]; simp

variable [M.Linear] {s t : ℝ}

theorem step_eq_ker (o : Option Fld) {n} (r : M.Ratio n t) (z : 0 ≤ t) : let a i := outside (M i) (datum.emb (o.getD 0)) (Has o (n i))
    Entries Adm a ∧ step F o t = (F.act a).ker := by
  intro a
  suffices ∃ T, IsOper Adm T ∧ step F o t = (F.oper Unit Unit T).ker ∧ a = operMatrix M M T by
    obtain ⟨T, h, e, k⟩ := this
    rw [e, k, Acts.oper, op_eq_act F (fun _ => Fin.cast (by simp)) fun i _ u => by
      simp [Space.monomials, Fin.ext_iff, Nat.mod_eq_of_lt (show u < M i by simpa using u.2)]]
    exact ⟨h.entries Width.Linear.short, rfl⟩
  cases o with
  | none =>
    refine ⟨_, IsOper.id.sub (.cut n), ?_, by ext; simp [a, outside, operMatrix, coeff_cut]; grind⟩
    rw [F.oper_sub .id (.cut n), ← Acts.rem, F.rem_X_pow r]
    ext x; simp [Acts.mem_polys, sub_eq_zero, @eq_comm _ x]
  | some b =>
    refine ⟨_, .jet (.adm (datum.emb b)) n, ?_, by ext; simp [a, outside, operMatrix, coeff_cut]; grind⟩
    rw [step, Acts.kernel, F.polys_eq_top (by simp), top_inf_eq]
    rw [Acts.jet, F.oper_cut_congr (T := fun _ p => p) (S := fun _ p => taylor (datum.emb b) p) .id (.taylor (.adm _)) (M.ratio_len z) r]

theorem rk_step (b) (z : 0 ≤ t) (l : t ≤ 1) : rk (step F (some b) t) = 1 - t := F.rk_kernel (.adm _) z l (by simp)

theorem step_anti (b) (l : s ≤ t) : step F (some b) t ≤ step F (some b) s := inf_le_inf_left _ fun x m => by
  rw [Lin.Map.mem_preimage, Lin.Sub.mem_bot] at m ⊢
  rw [← F.cut_jet (.adm _) l, m, map_zero]

end RankTwoForms.Integers.Pascal.Intrinsic
