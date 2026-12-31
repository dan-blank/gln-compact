import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.GaloisData
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Derivative

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem a_isom (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : ‖σ • x‖ = ‖x‖ :=
  norm_padicAbsGalois_smul (σ : padicAbsGaloisGroup p) x

theorem a_smul_sub (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x - y) = σ • x - σ • y :=
  map_sub (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x y

theorem a_smul_add (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x + y) = σ • x + σ • y :=
  map_add (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x y

theorem a_smul_mul (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x * y) = σ • x * σ • y :=
  map_mul (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x y

theorem a_smul_one (σ : padicInertiaSubgroup p) : σ • (1 : ℂ_[p]) = 1 :=
  map_one (galoisExtendCompletion (σ : padicAbsGaloisGroup p))

theorem a_smul_zero (σ : padicInertiaSubgroup p) : σ • (0 : ℂ_[p]) = 0 :=
  map_zero (galoisExtendCompletion (σ : padicAbsGaloisGroup p))

theorem a_mul_smul (σ τ : padicInertiaSubgroup p) (x : ℂ_[p]) : (σ * τ) • x = σ • (τ • x) := by
  show ((σ * τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • x = (σ : padicAbsGaloisGroup p) • ((τ : padicAbsGaloisGroup p) • x)
  rw [Subgroup.coe_mul]
  exact mul_smul _ _ _

theorem a_smul_ι (σ : padicInertiaSubgroup p) (a : ℤ_[p]) : σ • (rankOneBaseCp p).ι a = (rankOneBaseCp p).ι a :=
  AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ a

theorem a_smul_sum (σ : padicInertiaSubgroup p) {ι : Type} (s : Finset ι) (f : ι → ℂ_[p]) :
    σ • (∑ i ∈ s, f i) = ∑ i ∈ s, σ • f i :=
  map_sum (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) f s

theorem a_sum_le {ι : Type} (s : Finset ι) (f : ι → ℂ_[p]) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem a_sqrt_mul (x : ℝ) : Real.sqrt p * (x / p) = x * (Real.sqrt p)⁻¹ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hs : Real.sqrt p ≠ 0 := (Real.sqrt_pos.2 hp0).ne'
  have e : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
  calc Real.sqrt p * (x / p) = Real.sqrt p * (x / (Real.sqrt p * Real.sqrt p)) := by rw [e]
    _ = x * (Real.sqrt p)⁻¹ := by field_simp

theorem a_seq (P : ℕ → ℂ_[p] → Prop) (B : ℕ → ℝ) (y0 : ℂ_[p]) (h0 : P 0 y0)
    (hs : ∀ j Y, P j Y → ∃ Y', ‖Y' - Y‖ ≤ B j ∧ P (j + 1) Y') :
    ∃ s : ℕ → ℂ_[p], ∀ j, P j (s j) ∧ ‖s (j + 1) - s j‖ ≤ B j := by
  choose F hF using hs
  let g : (j : ℕ) → {Y : ℂ_[p] // P j Y} := fun j =>
    Nat.rec ⟨y0, h0⟩ (fun j Y => ⟨F j Y.1 Y.2, (hF j Y.1 Y.2).2⟩) j
  exact ⟨fun j => (g j).1, fun j => ⟨(g j).2, (hF j (g j).1 (g j).2).1⟩⟩

theorem exists_open_normal_subgroup_inertia_subset (S : Set (padicInertiaSubgroup p)) (hS : S ∈ 𝓝 (1 : padicInertiaSubgroup p)) :
    ∃ H1 : Subgroup (padicInertiaSubgroup p), IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧
      (∀ g : padicInertiaSubgroup p, ∀ h ∈ H1, g * h * g⁻¹ ∈ H1) ∧ (H1 : Set (padicInertiaSubgroup p)) ⊆ S := by
  obtain ⟨U, hUS, hU, h1U⟩ := mem_nhds_iff.1 hS
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1U
  exact ⟨N.toSubgroup, N.isOpen', fun g h hh => N.isNormal'.conj_mem h hh g,
    fun x hx => hUS (hN hx)⟩

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
