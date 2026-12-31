import GaussianModel.SteinbergRankThree.Frobenius.LatticeCalculus
import GaussianModel.SteinbergRankThree.Frobenius.ProjectivePlane.Main

namespace SteinbergRankThree.Frobenius
open Filter Topology Unif
noncomputable section

variable {p : ℕ} [Fact p.Prime] {ϖ : Unif p} {M : Type} [CommMonoid M] [MulDistribMulAction ϖ.group M]
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [PartialOrder C] [IsOrderedAddMonoid C] [IsOrderedModule ℝ C] {H : C}
  {J O : Subgroup ϖ.group} {T : Multiset ϖ.group} {X Y : M} {w : ϖ.group → ℝ}

theorem Unif.Fixes.mono {A : Type*} {F : ϖ.group → A} (h : Fixes J F) (l : O ≤ J) : Fixes O F := fun g k m => h g k (l m)

def ap (T : Multiset ϖ.group) (X : M) : M := (T.map (· • X)).prod

def Stable (J : Subgroup ϖ.group) (X : M) : Prop := ∀ k ∈ J, k • X = X

theorem Stable.one : Stable J (1 : M) := fun _ _ => smul_one _

theorem Stable.mul (x : Stable J X) (y : Stable J Y) : Stable J (X * Y) := fun k m => by rw [smul_mul', x k m, y k m]

theorem Stable.pow (x : Stable J X) (n : ℕ) : Stable J (X ^ n) := fun k m => by rw [smul_pow', x k m]

theorem Stable.mono (x : Stable J X) (l : O ≤ J) : Stable O X := fun k m => x k (l m)

@[simp] theorem ap_zero : ap (0 : Multiset ϖ.group) X = 1 := rfl

@[simp] theorem ap_cons (g) : ap (g ::ₘ T) X = g • X * ap T X := by simp [ap]

namespace Graded
variable (𝒦 : Graded ϖ M H)

@[simp] theorem cls_one : 𝒦.cls 1 = 0 := by simpa using 𝒦.cls_mul 1 1

attribute [simp] cls_mul cls_smul act_H

@[simp] theorem cls_pow (X) (n : ℕ) : 𝒦.cls (X ^ n) = (n : ℝ) • 𝒦.cls X := by induction n <;> simp [pow_succ, add_smul, *]

def acts (T : Multiset ϖ.group) : C →L[ℝ] C := (T.map 𝒦.act).sum

@[simp] theorem acts_zero (a) : 𝒦.acts 0 a = 0 := rfl

@[simp] theorem acts_cons (g a) : 𝒦.acts (g ::ₘ T) a = 𝒦.act g a + 𝒦.acts T a := by simp [acts]

@[simp] theorem cls_ap (T X) : 𝒦.cls (ap T X) = 𝒦.acts T (𝒦.cls X) := by induction T using Multiset.induction <;> simp [*]

include 𝒦

theorem H_nonneg : 0 ≤ H := 𝒦.interior.self_of_nhds

theorem le_norm : ∃ c > 0, ∀ a : C, a ≤ (c * ‖a‖) • H := by
  obtain ⟨r, p, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 𝒦.interior
  refine ⟨r⁻¹, by positivity, fun a => ?_⟩
  obtain rfl | n := eq_or_ne a 0
  · simp
  have n := norm_pos_iff.2 n
  have := smul_nonneg (a := r⁻¹ * ‖a‖) (by positivity) (@h (H - (r / ‖a‖) • a) (by simp [norm_smul, abs_of_pos p, n.ne']))
  rwa [smul_sub, smul_smul, show r⁻¹ * ‖a‖ * (r / ‖a‖) = 1 by field_simp, one_smul, sub_nonneg] at this

theorem exists_le (a : C) : ∃ c > (0 : ℝ), a ≤ c • H := by
  obtain ⟨c, p, h⟩ := 𝒦.le_norm
  exact ⟨c * ‖a‖ + 1, by positivity, (h a).trans (smul_le_smul_of_nonneg_right (by simp) 𝒦.H_nonneg)⟩

end Graded

namespace Calculus.IsRadius
variable {𝒦 : Calculus ϖ M H} {ρ : M → ℝ} (h : 𝒦.IsRadius ρ)
include h

theorem pow (X) (n : ℕ) : n * ρ X ≤ ρ (X ^ n) := by
  induction n with
  | zero => simpa using h.nonneg 1
  | succ n ih => push_cast [pow_succ]; linarith [h.concave (X ^ n) X]

end Calculus.IsRadius
end
end SteinbergRankThree.Frobenius
