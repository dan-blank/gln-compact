import Functoriality.SmallRank.Statements.SymplecticTransfer.FlatSectionStatements
import Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Functoriality.SmallRank.LFunctions.LocalFactors.LaurentEntire
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ)
namespace LA
theorem det_ne (a : GL (Fin n) (Fv F v)) : a.val.det ≠ 0 := a.det_ne_zero
theorem norm_det_pos₂ (a : GL (Fin n) (Fv F v)) : 0 < ‖a.val.det‖ := norm_pos_iff.2 (det_ne a)
theorem ofReal_norm_det_ne_zero (a : GL (Fin n) (Fv F v)) : ((‖a.val.det‖ : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (norm_det_pos₂ a).ne'
theorem half_cast (a : GL (Fin n) (Fv F v)) :
    ((‖a.val.det‖ ^ (1 / 2 : ℝ) : ℝ) : ℂ) = ((‖a.val.det‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) := by
  rw [Complex.ofReal_cpow (norm_nonneg _)]; norm_num
open Classical in
def closedBallIndicator (c : Fin n → Fv F v) (r : ℝ) (hr : 0 < r) : SchwartzBruhatSpace n v :=
  ⟨fun x => if ‖x - c‖ ≤ r then 1 else 0, by
    have ho : IsOpen {x : Fin n → Fv F v | ‖x - c‖ ≤ r} :=
      (vec_ball_open hr).preimage (continuous_id.sub continuous_const)
    have hc : IsCompact {x : Fin n → Fv F v | ‖x - c‖ ≤ r} := by
      simpa [Metric.closedBall, dist_eq_norm] using isCompact_closedBall c r
    refine ⟨?_, HasCompactSupport.intro hc fun x hx => if_neg hx⟩
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    by_cases h : ‖x - c‖ ≤ r
    · exact ⟨_, ho, h, fun y hy => (if_pos hy).trans (if_pos h).symm⟩
    · exact ⟨_, hc.isClosed.isOpen_compl, h, fun y hy => (if_neg hy).trans (if_neg h).symm⟩⟩
open Classical in
theorem closedBallIndicator_apply (c : Fin n → Fv F v) (r : ℝ) (hr : 0 < r) (x) :
    (closedBallIndicator c r hr).1 x = if ‖x - c‖ ≤ r then 1 else 0 := rfl
variable (n v) in
def oS : SchwartzBruhatSpace n v := closedBallIndicator 0 1 one_pos
theorem oS_val_eq_oneO : (oS n v).1 = integralVectorIndicator n v := by
  ext x; simp [oS, closedBallIndicator_apply, integralVectorIndicator]
theorem oS_apply_zero : (oS n v).1 0 = 1 := by simp [oS, closedBallIndicator_apply]
theorem oS_ne_zero : oS n v ≠ 0 := fun h => by
  have := oS_apply_zero (n := n) (v := v); rw [h] at this; simp at this
theorem ω_mul (x y : M.G) (Φ) : M.ω (x * y) Φ = M.ω x (M.ω y Φ) := by rw [map_mul]; rfl
theorem eq_of_ω {x y : M.G} (h : M.pr x = M.pr y) {Φ : SchwartzBruhatSpace n v} (h0 : M.ω y Φ ≠ 0)
    (e : M.ω x Φ = M.ω y Φ) : x = y := by
  rcases M.eq_or_eq_central_mul_of_proj_eq h with h | h
  · exact h
  · rw [h, ω_mul, M.weilRep_central_eq_neg] at e
    exact absurd (by
      have : (2 : ℂ) • M.ω y Φ = 0 := by rw [two_smul]; nth_rewrite 1 [← e]; simp
      simpa using this) h0
theorem weilRepresentation_levi_unipotent_apply (a b) (Φ : SchwartzBruhatSpace n v) (x) : (M.ω (M.mt a * M.nt b) Φ).1 x =
    (M.γψ a.val.det)⁻¹ * ((‖a.val.det‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
      ((ψ (((x ᵥ* a.val) ᵥ* b.1) ⬝ᵥ (x ᵥ* a.val) / 2) : ℂ) * Φ.1 (x ᵥ* a.val)) := by
  rw [ω_mul, M.ω_m, M.ω_n, half_cast]
theorem exists_lev {U : Set M.K'} (hU : IsOpen U) (h1 : 1 ∈ U) :
    ∃ m, ∀ k ∈ Kvc n v m, ∃ h : k ∈ M.K', (⟨k, h⟩ : M.K') ∈ U := by
  obtain ⟨m, hm⟩ := exists_Kvc ((M.K'_open.isOpenMap_subtype_val U hU).mem_nhds ⟨1, h1, rfl⟩)
  exact ⟨m, fun k hk => by obtain ⟨k', h, rfl⟩ := hm k hk; exact ⟨k'.2, h⟩⟩
theorem open_of_nhds {X : Type} (f : M.G → X) (h : ∀ᶠ k : M.K' in 𝓝 1, ∀ x, f (x * M.s k) = f x) :
    IsOpen {k : M.K' | ∀ x, f (x * M.s k) = f x} := by
  rw [← M.coe_compactStabilizer]
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  rw [M.coe_compactStabilizer]; exact h
theorem ev_K {U : Set (Sp n (Fv F v))} (h : U ∈ 𝓝 1) : ∀ᶠ k : M.K' in 𝓝 1, k.1 ∈ U :=
  continuous_subtype_val.continuousAt.preimage_mem_nhds h
theorem ev_ω (Φ : SchwartzBruhatSpace n v) : ∀ᶠ k : M.K' in 𝓝 1, M.ω (M.s k) Φ = Φ :=
  (M.ω_smooth Φ).mem_nhds (by simp)
theorem ev_f {X : Type} {f : M.G → X} (h : IsOpen {k : M.K' | ∀ x, f (x * M.s k) = f x}) :
    ∀ᶠ k : M.K' in 𝓝 1, ∀ x, f (x * M.s k) = f x := h.mem_nhds (by simp)
theorem ev_conj (y : M.G) {p : M.K' → Prop} (hp : ∀ᶠ k in 𝓝 1, p k) :
    ∀ᶠ k : M.K' in 𝓝 1, ∃ k', p k' ∧ y * M.s k = M.s k' * y := by
  obtain ⟨U, hU, ho, h1⟩ := mem_nhds_iff.1 (hp.and (ev_ω M (M.ω y (oS n v))))
  have hV := (M.K'_open.isOpenMap_subtype_val U ho).preimage
    (f := fun g => M.pr y * g * (M.pr y)⁻¹) (by fun_prop)
  filter_upwards [ev_K M (hV.mem_nhds ⟨1, h1, by simp⟩), ev_ω M (oS n v)] with k ⟨k', hk', e⟩ hk
  refine ⟨k', (hU hk').1, eq_of_ω M (Φ := oS n v) ?_ ?_ ?_⟩
  · simp only [map_mul, M.projSection]; rw [e]; simp
  · rw [ω_mul, (hU hk').2]
    intro h
    have := congrArg (M.ω y⁻¹) h
    rw [← ω_mul] at this
    exact oS_ne_zero (by simpa using this)
  · rw [ω_mul, ω_mul, hk, (hU hk').2]
end LA
end SymplecticTransfer
