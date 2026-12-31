import GaussianModel.Foundations.Existence.TracialUltrapower.Lift
import GaussianModel.Foundations.Existence.TracialUltrapower.TraceAlgebra

noncomputable section
namespace GaussianFoundations.Existence
open Filter Topology BoundedContinuousFunction Equiv Model
open scoped CStarAlgebra

namespace Model
variable {N M : Type} [TracialVonNeumannAlgebra N] [TracialVonNeumannAlgebra M]

theorem nrm_cfc_le {y z : N} {g : ℝ → ℝ} (k : Continuous g) (l : cfc g y ≤ z) : ‖cfc (fun t => max (g t) 0) y‖₂ ≤ ‖z‖₂ := by
  have p : 0 ≤ cfc (fun t => max (g t) 0) y := cfc_nonneg (by simp)
  have e : ‖cfc (fun t => max (g t) 0) y‖₂ ^ 2 = tr (cfc (fun t => max (g t) 0) y * cfc g y) := by
    rw [nrm_sq, p.star_eq, ← cfc_mul .., ← cfc_mul ..]; exact congrArg tr (cfc_congr fun _ _ => by grind)
  have := (tr_mul_mono p l).trans ((le_abs_self _).trans (abs_tr_mul_le ..))
  nlinarith [nrm_nonneg z]

theorem exists_bounded_near {A : Type} [CStarAlgebra A] (π : A →⋆ₐ[ℂ] N) {x : N} (s : IsSelfAdjoint x) (a : A) :
    ∃ b, ‖b‖ ≤ ‖x‖ ∧ ‖x - π b‖₂ ≤ 3 * ‖x - π a‖₂ := by
  obtain ⟨b, r, l⟩ : ∃ b, IsSelfAdjoint b ∧ ‖x - π b‖₂ ≤ ‖x - π a‖₂ := by
    refine ⟨(2⁻¹ : ℂ) • (a + star a), by simp [IsSelfAdjoint, add_comm], ?_⟩
    have : x - π ((2⁻¹ : ℂ) • (a + star a)) = (2⁻¹ : ℂ) • (x - π a + star (x - π a)) := by simp [map_star, s.star_eq]; module
    grw [this, nrm_smul, nrm_add_le, nrm_star]; norm_num; linarith
  have r' := r.map π
  refine ⟨cfc (fun t => t - max (t - ‖x‖) 0 + max (-‖x‖ - t) 0) b, norm_cfc_le (by simp) fun t _ => ?_, ?_⟩
  · have := norm_nonneg x
    rw [Real.norm_eq_abs]; grind
  have h := nrm_cfc_le (y := π b) (z := π b - x) (g := (· - ‖x‖)) (by fun_prop)
    (by rw [cfc_sub .., cfc_id' ℝ (π b), cfc_const ..]; gcongr; exact s.le_algebraMap_norm_self)
  have k := nrm_cfc_le (y := π b) (z := x - π b) (g := (-‖x‖ - ·)) (by fun_prop)
    (by rw [cfc_sub .., cfc_id' ℝ (π b), cfc_const .., map_neg]; gcongr; exact s.neg_algebraMap_norm_le_self)
  rw [π.map_cfc _ b (hφ := map_continuous π), cfc_add .., cfc_sub .., cfc_id' ℝ (π b), ← sub_sub, ← sub_add]
  grw [nrm_sub_le, nrm_add_le, h, k, nrm_sub_rev (π b), l]; linarith

theorem exists_diagonal {U : Filter ℕ} [U.NeBot] (l : U ≤ atTop) (π : (ℕ →ᵇ N) →⋆ₐ[ℂ] M) (t : ∀ a : ℕ →ᵇ N, Tendsto (fun n => ‖a n‖₂) U (𝓝 ‖π a‖₂))
    {x : M} {c : ℝ} (h : ∀ ε > 0, ∃ a, ‖a‖ ≤ c ∧ ‖x - π a‖₂ < ε) : ∃ a, π a = x := by
  classical
  choose a B e using fun i : ℕ => h (1 / (i + 1)) (by positivity)
  let P n i := ∀ j ≤ i, ‖a j n - a i n‖₂ < 2 * (1 / (j + 1))
  have ev i : ∀ᶠ n in U, P n i := (Set.finite_Iic i).eventually_all.2 fun j (m : j ≤ i) => (t (a j - a i)).eventually_lt_const <| by
    grw [map_sub, nrm_triangle _ x, nrm_sub_rev]; linarith [e i, e j, Nat.one_div_le_one_div (α := ℝ) m]
  let b := ofNormedAddCommGroupDiscrete (fun n => a (n.findGreatest (P n)) n) c fun n => (norm_coe_le_norm ..).trans (B _)
  have k j : ‖π (a j - b)‖₂ ≤ 2 * (1 / (j + 1)) := le_of_tendsto (t _) <| by
    filter_upwards [ev j, l (eventually_ge_atTop j)] with n p m using (Nat.findGreatest_spec m p j (Nat.le_findGreatest m p)).le
  have : ‖x - π b‖₂ ≤ 3 * 0 := ge_of_tendsto' (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 3) fun j => by
    grw [nrm_triangle _ (π (a j)), ← map_sub, k]; linarith [e j]
  exact ⟨b, (sub_eq_zero.1 (nrm_eq_zero.1 (le_antisymm (by simpa) (by simp)))).symm⟩

theorem exists_limit (N : Type) [TracialVonNeumannAlgebra N] {U : Ultrafilter ℕ} (l : (U : Filter ℕ) ≤ atTop) :
    ∃ (M : Type) (_ : TracialVonNeumannAlgebra M) (π : (ℕ →ᵇ N) →⋆ₐ[ℂ] M), Function.Surjective π ∧ ∀ a : ℕ →ᵇ N, Tendsto (fun n => τ (a n)) U (𝓝 (τ (π a))) := by
  have (a : ℕ →ᵇ N) : ∃ z, Tendsto (fun n => τ (a n)) U (𝓝 z) :=
    let T : N →L[ℂ] ℂ := ⟨τ, continuous_τ⟩
    ((isCompact_closedBall (0 : ℂ) (‖T‖ * ‖a‖)).ultrafilter_le_nhds' (U.map fun n => τ (a n))
      (Ultrafilter.mem_map.2 (univ_mem' fun n => (mem_closedBall_zero_iff (E := ℂ)).2 (T.le_opNorm_of_le (a.norm_coe_le_norm n))))).imp fun _ => And.right
  choose φ t using this
  have u {a z} (h) : φ a = z := tendsto_nhds_unique (t a) h
  obtain ⟨M, T, π, e, d⟩ := exists_hull_of_cstar ⟨⟨φ, fun a b => u (by simpa using (t a).add (t b))⟩, fun c a => u (by simpa using (t a).const_mul c)⟩
    (fun a b => u ((t (b * a)).congr fun _ => τ_comm _ _)) fun a => open ComplexOrder in ge_of_tendsto' (t _) fun n => τ_nonneg (star_mul_self_nonneg (a n))
  replace t (a : ℕ →ᵇ N) : Tendsto (fun n => τ (a n)) U (𝓝 (τ (π a))) := e a ▸ t a
  have k (x : M) (s : IsSelfAdjoint x) : ∃ a, π a = x := by
    refine exists_diagonal l π (fun a => ?_) (c := ‖x‖) fun ε p => ?_
    · simpa [tracialL2Norm, tr_def, map_star] using ((Complex.continuous_re.tendsto _).comp (t (star a * a))).sqrt
    · obtain ⟨a, h⟩ := d x (ε / 3) (by positivity)
      exact (exists_bounded_near π s a).imp fun b k => ⟨k.1, by linarith⟩
  refine ⟨M, T, π, fun x => ?_, t⟩
  obtain ⟨a, ha⟩ := k _ (realPart x).2
  obtain ⟨b, hb⟩ := k _ (imaginaryPart x).2
  exact ⟨a + Complex.I • b, by rw [map_add, map_smul, ha, hb, realPart_add_I_smul_imaginaryPart]⟩

end Model

end GaussianFoundations.Existence
