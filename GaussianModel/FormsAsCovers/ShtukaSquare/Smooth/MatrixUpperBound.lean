import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.MatrixAsOperator

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations.Laurent QuaternionForms Submodule Filter Topology
open scoped ENNReal

variable {R 𝔾 Ω γ κ : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] [Fintype Ω] [Fintype γ] [Fintype κ] {Y : Geometry R} {C a w t T r ε : ℝ}

theorem exists_finset_near {Λ V ι : Type} [Ring Λ] [AddCommGroup V] [Module Λ V] (G : Gauge Λ) {X : Submodule Λ V} {A : ι → Submodule Λ V} {c : ℝ≥0∞}
    (fin : G X ⊥ ≠ ∞) (h : G X (⨆ i, A i) < c) : ∃ S : Finset ι, G X (⨆ i : S, A i) < c := by
  have mono : Monotone fun S : Finset ι => S.sup A := fun _ _ => Finset.sup_mono
  rw [iSup_eq_iSup_finset] at h
  simp only [← Finset.sup_eq_iSup] at h
  rw [G.iSup_right (i := ∅) mono.directed_le (by rwa [Finset.sup_empty])] at h
  obtain ⟨S, l⟩ := iInf_lt_iff.1 h
  exact ⟨S, (G.anti_right (Finset.sup_le fun i m => le_iSup (fun i : S => A i) ⟨i, m⟩)).trans_lt l⟩

theorem Space.narrow (Y : Space R) {v : ℝ} {d : ℕ} (vol : ∀ t > 0, Y.len (Y.Γ t) = v * t ^ d) (p : 0 < t) (q : 0 < ε) :
    ∀ᶠ δ in 𝓝 0, ∀ τ ∈ sec R δ, 1 - δ ≤ ‖τ‖ → Y.G (Y.Γ t) (Y.im τ (t - δ)) ≤ .ofReal ε := by
  filter_upwards [eventually_lt_nhds p, (Continuous.tendsto (f := fun δ => v * t ^ d - (1 - δ) * (v * (t - δ) ^ d)) (by fun_prop) 0).eventually_lt_const (u := ε) (by simpa)]
    with δ lt small τ s rank
  have sub : Y.im τ (t - δ) ≤ Y.Γ t := by simpa using Y.im_le s (t - δ)
  have x := Y.len_sup sub le_rfl
  have y := (mul_le_mul_of_nonneg_right rank (Y.len_nonneg _)).trans (Y.le_len_im s (t - δ))
  rw [sup_eq_right.2 sub, vol t p] at x; rw [vol _ (sub_pos.2 lt)] at y
  exact (ENNReal.le_ofReal_iff_toReal_le (Y.ne_top le_rfl) q.le).2 (by linarith)

theorem Space.len_quot (Y : Space R) {X} (h : X ≤ Y.Γ t) : (Y.G (Y.Γ t) X).toReal = Y.len (Y.Γ t) - Y.len X := by
  rw [eq_sub_iff_add_eq', ← Y.len_sup h le_rfl, sup_eq_right.2 h]

theorem Space.Uniform.generate {Y : Space R} (hom : Y.Uniform 𝔾 C) (sym : Y.Symmetric 𝔾) (ample : Y.Ample) (pa : 0 < a) (p : 0 < t) :
    Y.G (Y.Γ (a + t)) (⨆ σ : sec R a, Y.im σ t) = 0 := by
  obtain ⟨n, pn, small⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat a).const_mul C).eventually_le_const (u := t) (by simpa))).exists
  have pw : 0 < a / n := by positivity
  rw [← mul_div_cancel₀ a (Nat.cast_ne_zero.2 pn.ne')]
  generalize a / n = w at small pw
  clear pn
  induction n with
  | zero => exact Y.G.eq_zero (le_iSup_of_le ⟨1, by simpa using const_mem (one_mem (consts R))⟩ (by simp))
  | succ n i =>
    refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε q _ => ?_)
    obtain ⟨N, h⟩ := hom (t := n * w + t) (ε := min 1 ε) pw (by nlinarith [n.cast_nonneg (α := ℝ)]) (by positivity)
    obtain ⟨σ, s, u⟩ := ample.unit pw.le
    obtain ⟨g, c, h⟩ := h σ s ((min_le_left ..).trans (isUnit_iff_rank.1 u).ge)
    rw [show ((n + 1 : ℕ) : ℝ) * w = w + n * w by push_cast; ring, add_assoc, add_comm 0]
    refine (Y.G.triangle ..).trans (add_le_add (h.trans (by simp)) (Y.G.iSup_eq_zero.2 fun j => ?_).le)
    refine nonpos_iff_eq_zero.1 ((Y.G.anti_right ?_).trans ((Y.G.map_le ..).trans i.le))
    exact (Y.times_iSup ..).trans_le (iSup_le fun σ' => le_iSup_of_le ⟨_, mul_mem_sec (const_mul_mem (c j).2 (sym.sec (g j) s)) σ'.2⟩ (Y.times_mul ..).ge)

variable (sym : Y.Symmetric 𝔾) (strong : Y.Strong 𝔾) (hom : Y.Uniform 𝔾 C) (M : Y.Quotient)
include sym strong hom

end FormsAsCovers.Blur
