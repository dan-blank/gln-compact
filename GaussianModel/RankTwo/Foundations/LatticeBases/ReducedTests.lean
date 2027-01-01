import GaussianModel.RankTwo.Foundations.LatticeBases.Reduction
import GaussianModel.RankTwo.Foundations.ValuedFields.Fibre

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {M N : K.Mod ι} {θ θ' t : ℝ}

@[simp] theorem rkMod_inf_ball (θ : ℝ) (M : K.Mod ι) : rkMod θ (M ⊓ ball 0) = rkMod θ M := by simp [rkMod]
@[simp] theorem rkMod_move (θ g) (M : K.Mod ι) : rkMod θ (move g M) = rkMod θ M := by rw [rkMod, rkMod, ← len_move g (M ⊓ _)]; simp [-len_move]
theorem rkMod_mono (l : θ ≤ θ') (m : M ≤ N) (h : 0 < θ := by positivity) : rkMod θ M ≤ rkMod θ' N :=
  le_trans (by unfold rkMod; gcongr <;> within) (len_div_mono (Y := N ⊓ ball 0) inf_le_right h l)

@[gcongr] theorem rkMod_le_rkMod (h : 0 < θ) (l : θ ≤ θ') (m : M ≤ N) : rkMod θ M ≤ rkMod θ' N := rkMod_mono l m

theorem rk_fib_le_rkMod (M : K.Mod ι) (h : 0 < θ := by positivity) : rk (fib M) ≤ rkMod θ M :=
  (le_div_iff₀' h).2 (by simpa using mul_rk_lead_le M h.le)

theorem rkMod_le_rk_lead (M : K.Mod ι) (h : 0 < θ := by positivity) : rkMod θ M ≤ rk (lead θ M) :=
  (div_le_iff₀' h).2 (by simpa using le_mul_rk_lead M h.le)

theorem rkMod_le_rk_span (M : K.Mod ι) (h : 0 < θ := by positivity) : rkMod θ M ≤ rk (span M) := (rkMod_le_rk_lead M).trans (rk_lead_le ..)

theorem tendsto_rkMod_zero (M : K.Mod ι) : Tendsto (rkMod · M) (𝓝[>] 0) (𝓝 (rk (fib M))) := fib_inf_ball M ▸ tendsto_len_div inf_le_right

theorem tendsto_rkMod_atTop (M : K.Mod ι) : Tendsto (rkMod · M) atTop (𝓝 (rk (span M))) := by
  simpa [rkMod] using tendsto_len_div_atTop (M ⊓ ball 0)

variable (f : Mat ι κ) (W X Y Z : K.Sub ι)

@[simp] theorem fib_lat_map : fib ((lat X).map f) = (red X).map f := by rw [fib_map f (by simp), fib_lat]

theorem test_le_rk_map (h : 0 < θ := by positivity) : test θ f X ≤ rk (X.map f) := by simpa [test_eq_rkMod] using rkMod_le_rk_span ((lat X).map f) h
theorem rk_map_red_le_test (h : 0 < θ := by positivity) : rk ((red X).map f) ≤ test θ f X := by simpa [test_eq_rkMod] using rk_fib_le_rkMod ((lat X).map f) h
@[simp] theorem test_perm (θ g) : test θ f (perm g X) = test θ f X := by simpa [test_eq_rkMod, -rkMod_move] using rkMod_move θ g ((lat X).map f)

@[gcongr] theorem test_le_test {X Y : K.Sub ι} (h : 0 < θ) (l : θ ≤ θ') (m : X ≤ Y) : test θ f X ≤ test θ' f Y := by simp only [test_eq_rkMod]; gcongr
theorem tendsto_test_zero : Tendsto (test · f X) (𝓝[>] 0) (𝓝 (rk ((red X).map f))) := by simpa [test_eq_rkMod] using tendsto_rkMod_zero ((lat X).map f)
theorem tendsto_test_atTop : Tendsto (test · f X) atTop (𝓝 (rk (X.map f))) := by simpa [test_eq_rkMod] using tendsto_rkMod_atTop ((lat X).map f)
theorem excMod_eq_test (h : 0 < θ := by positivity) : excMod θ X Y = test θ (.fst + .snd) (X.prod Y) - rk Y := by
  rw [test_eq_rk .., excMod_eq_excess .., Lax.map_prod, ← Lin.Sub.sup_eq_map, exc, Spec.rk_eq]

theorem excMod_of_le {X Y : K.Sub ι} (l : X ≤ Y) : excMod θ X Y = 0 := by rw [excMod, len_of_le (le_sup_of_le_left (by simpa)), zero_div]
@[simp] theorem excMod_self : excMod θ X X = 0 := excMod_of_le le_rfl
@[simp] theorem excMod_perm (θ g) : excMod θ (perm g X) (perm g Y) = excMod θ X Y := by rw [excMod, excMod, ← len_move g (lat X)]; simp [-len_move]
theorem reducedExcess_le_excess (h : 0 < θ := by positivity) : excMod θ X Y ≤ exc X Y := (excMod_eq_excess X Y).trans_le ((redMod θ).toSpec.excess_spec_le X Y)
theorem excMod_mono (l : θ ≤ θ') (h : 0 < θ := by positivity) : excMod θ X Y ≤ excMod θ' X Y := by
  rw [excMod_eq_test X Y h, excMod_eq_test X Y (h.trans_le l)]; gcongr

@[gcongr] theorem excMod_le_excMod {W X Y Z : K.Sub ι} (h : 0 < θ) (l : θ ≤ θ') (a : W ≤ Y) (b : Z ≤ X) : excMod θ W X ≤ excMod θ' Y Z :=
  le_trans (by unfold excMod; gcongr <;> within) (excMod_mono Y Z l)

theorem tendsto_excMod_atTop : Tendsto (excMod · X Y) atTop (𝓝 (exc X Y)) :=
  .congr' ((eventually_gt_atTop 0).mono fun _ h => (excMod_eq_test X Y h).symm)
    (by simpa [exc, ← Lin.Sub.sup_eq_map] using (tendsto_test_atTop (.fst + .snd) (X.prod Y)).sub_const (rk Y))

@[simp] theorem distMod_self : distMod θ X X = 0 := by simp [distMod]
@[simp] theorem distMod_perm (θ g) : distMod θ (perm g X) (perm g Y) = distMod θ X Y := by simp [distMod]
theorem distMod_le_dist (h : 0 < θ := by positivity) : distMod θ X Y ≤ dist X Y := add_le_add (reducedExcess_le_excess X Y) (reducedExcess_le_excess Y X)

theorem distMod_mono (l : θ ≤ θ') (h : 0 < θ := by positivity) : distMod θ X Y ≤ distMod θ' X Y := by unfold distMod; gcongr
@[gcongr] theorem distMod_le_distMod (h : 0 < θ) (l : θ ≤ θ') : distMod θ X Y ≤ distMod θ' X Y := distMod_mono X Y l

theorem abs_test_sub_le (h : 0 < θ := by positivity) : |test θ f X - test θ f Y| ≤ distMod θ X Y := by
  rw [test_eq_rk .., test_eq_rk .., distMod_eq_dist ..]; exact (abs_rk_sub_le ..).trans (dist_map_le ..)

theorem lipschitz_test (h : 0 < θ := by positivity) : LipschitzWith 1 (test (K := K) θ f) :=
  .mk_one fun X Y => (abs_test_sub_le f X Y).trans (distMod_le_dist X Y)

variable {T : Type*} [TopologicalSpace T] {X Y : T → K.Sub ι}

@[fun_prop] theorem continuous_test (h : 0 < θ) (x : Continuous X) : Continuous fun t => test θ f (X t) := (lipschitz_test f h).continuous.comp x

@[fun_prop] theorem continuous_excMod (h : 0 < θ) (x : Continuous X) (y : Continuous Y) : Continuous fun t => excMod θ (X t) (Y t) := by
  simp only [excMod_eq_excess _ _ h]; exact continuous_excess₃ ((redMod θ).toSpec.continuous.comp x) ((redMod θ).toSpec.continuous.comp y)

@[fun_prop] theorem continuous_distMod (h : 0 < θ) (x : Continuous X) (y : Continuous Y) : Continuous fun t => distMod θ (X t) (Y t) :=
  (continuous_excMod h x y).add (continuous_excMod h y x)

end RankTwoForms.ValuedField
