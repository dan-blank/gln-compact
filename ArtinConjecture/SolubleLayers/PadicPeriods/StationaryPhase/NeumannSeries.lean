import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.EllipticDominantTerm
import ForMathlib.Compatibility.MemLp

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.LT
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {T : Type} [NormedField T] [CharP T p] [PerfectRing T p] [IsUltrametricDist T]
  {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] {L : LT p T f κ} {d : Type} [Fintype d] [DecidableEq d]
  {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R] {τ : Teich p T R}
  [DecidableEq κ] [CompleteSpace R] {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C]
  {𝔼 : Type} [NormedAddCommGroup 𝔼] [Module R 𝔼] [IsBoundedSMul R 𝔼] [CompleteSpace 𝔼] [IsUltrametricDist 𝔼]
  {ν : Type} [Fintype ν]

variable (τ) in
structure Spec (τ' : Teich p T C) (φ : R →+* C) : Prop where
  tm : ∀ x, φ (τ.tm x) = τ'.tm x
  le : ∀ r, ‖φ r‖ ≤ ‖r‖ ^ τ'.e

theorem cont_of_le {V : Type} [NormedAddCommGroup V] (φ : V →+ C) {e M : ℝ} (e0 : 0 < e) (h : ∀ x, ‖φ x‖ ≤ M * ‖x‖ ^ e) : Continuous φ := by
  refine continuous_of_continuousAt_zero φ ?_
  rw [ContinuousAt, map_zero]
  exact squeeze_zero_norm h (by simpa [e0.ne'] using ((tendsto_norm_zero (E := V)).rpow_const (.inr e0.le)).const_mul M)

theorem Spec.ker {τ' : Teich p T C} {φ} (s : Spec τ τ' φ) {ρ : d → T} {g b m} (h : L.Adm ρ g b) (hm : L.IsMul m) (α β : Idx p d) :
    φ (L.ker τ.tm ρ (L.aff g b) m α β) = L.ker τ'.tm ρ (L.aff g b) m α β := by
  rw [ker_map h hm φ (cont_of_le φ.toAddMonoidHom (M := 1) τ'.e_pos (by simpa using s.le))]; simp only [s.tm]

variable (τ) in
def IsConvergentPrincipalPart (a : Idx p d → 𝔼) : Prop := ∃ ρ : T, ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ τ.Conv (fun _ => ρ) a

def Tri (S : Finset d) (g : Matrix d d (WittVector p κ)) : Prop :=
  (∀ i, IsUnit (g i i)) ∧ ∀ i j, j ≠ i → (i ∉ S ∧ j ∈ S) ∨ (p : WittVector p κ) ∣ g i j

theorem Tri.adm {S : Finset d} {g : Matrix d d (WittVector p κ)} (h : Tri S g) (b) {t : T} (h1 : ‖L.ξ‖ < ‖t‖ ^ 2) (h2 : ‖t‖ < 1) :
    L.Adm (fun i => t ^ (if i ∈ S then 2 else 1)) g b := by
  have t0 : 0 < ‖t‖ := by nlinarith [L.ξ_pos, norm_nonneg t]
  have : 2 < p ^ f := L.two_le.trans_lt (Nat.lt_pow_self hp.1.one_lt)
  refine ⟨fun i => ?_, fun i => ?_, h.1, fun i j e => (h.2 i j e).imp (fun k => ?_) fun k => ⟨k, ?_⟩⟩ <;> simp only [norm_pow, ← pow_mul]
  · exact pow_lt_one₀ t0.le h2 (by split_ifs <;> omega)
  · exact ((L.norm_smul _ _).trans_lt h1).trans_le (pow_le_pow_of_le_one t0.le h2.le (by split_ifs <;> omega))
  · exact pow_lt_pow_right_of_lt_one₀ t0 h2 (by simp [k])
  · exact pow_lt_pow_right_of_lt_one₀ t0 h2 (by split_ifs <;> omega)

variable (C) in
theorem IsConvergentPrincipalPart.op {a : Idx p d → 𝔼} (ha : IsConvergentPrincipalPart τ a) {S : Finset d} {g b m} (hg : Tri S g) {ρ₀ : d → T} (A₀ : L.Adm ρ₀ g b) (hm : L.IsMul m) :
    ∃ a' : Idx p d → 𝔼, IsConvergentPrincipalPart τ a' ∧ ∀ (τ' : Teich p T C) (φ : R →+* C) (Ψ : 𝔼 →SL[φ] C), Spec τ τ' φ →
      L.op τ'.tm ρ₀ (L.aff g b) m (fun β => Ψ (a β)) = fun α => Ψ (a' α) := by
  obtain ⟨r, r0, r1, ha⟩ := ha
  obtain ⟨t, t1, t2⟩ := L.exists_near (Real.sqrt_nonneg (max ‖L.ξ‖ ‖r‖)) ((Real.sqrt_lt' one_pos).2 (by simp [r1, L.norm_lt]))
  have t0 := (Real.sqrt_nonneg _).trans_lt t1
  rw [Real.sqrt_lt' t0, max_lt_iff] at t1
  obtain ⟨ρ, A, b1, b2⟩ : ∃ ρ : d → T, L.Adm ρ g b ∧ (∀ i, ‖r‖ ≤ ‖ρ i‖) ∧ ∀ i, ‖ρ i‖ ≤ ‖t‖ :=
    ⟨_, hg.adm b t1.1 t2, fun i => by rw [norm_pow]; exact t1.2.le.trans (pow_le_pow_of_le_one t0.le t2.le (by split_ifs <;> omega)),
      fun i => by rw [norm_pow]; exact pow_le_of_le_one t0.le t2.le (by split_ifs <;> omega)⟩
  replace ha := ha.mono (fun _ => r0) b1
  have le (α β) : ‖L.ker τ.tm ρ (L.aff g b) m α β • a β‖ ≤ ‖τ.tm (mon ρ α.1)‖ * (‖a β‖ * ‖τ.tm (mon ρ (-β.1))‖) :=
    (norm_smul_le _ _).trans ((mul_le_mul_of_nonneg_right (ker_le A hm α β) (norm_nonneg _)).trans_eq (by ring))
  refine ⟨fun α => ∑' β, L.ker τ.tm ρ (L.aff g b) m α β • a β, ⟨t, norm_pos_iff.1 t0, t2, .mono ?_ A.rad.1 b2⟩, fun τ' φ Ψ sp => ?_⟩
  · refine (null_iff fun _ => by positivity).2 fun δ hδ => ?_
    filter_upwards [(eventually_cofinite.1 (Tendsto.eventually ha (ge_mem_nhds hδ))).eventually_all.2 fun β _ =>
      (Tendsto.mul_const ‖a β‖ (principalPart_converges A.rad (isLaurentAnalyticOn_kernel (τ := τ) A hm (-β.1)))).eventually (ge_mem_nhds (show 0 * ‖a β‖ < δ by simpa))] with α H
    have a0 := τ.pos (mon_ne A.rad.1 α.1)
    rw [mon_neg, τ.norm_inv, mul_inv_le_iff₀' a0]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun β => ?_
    by_cases c : ‖a β‖ * ‖τ.tm (mon ρ (-β.1))‖ ≤ δ
    · exact (le α β).trans (by gcongr)
    have := H β c
    rw [mul_right_comm, mon_neg, τ.norm_inv, mul_inv_le_iff₀' a0] at this
    exact (norm_smul_le _ _).trans this
  ext α
  rw [op_indep A₀ hm A, Ψ.map_tsum (summable_of_le (by simpa using Tendsto.const_mul ‖τ.tm (mon ρ α.1)‖ ha) (le α))]
  simp only [LT.op, map_smulₛₗ, sp.ker A hm, smul_eq_mul]

end
end ArtinSoluble.P.Phase.LT
