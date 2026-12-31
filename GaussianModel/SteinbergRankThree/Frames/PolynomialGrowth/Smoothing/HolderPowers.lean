import GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Defs
import GaussianModel.SteinbergRankThree.Frames.Conjugates
import GaussianModel.SteinbergRankThree.Frames.Degrees.Basic
import GaussianModel.SteinbergRankThree.Frames.LeftFractions.Entropy.Main
import GaussianModel.SteinbergRankThree.Frames.TightSystems.Entropy.JetInclusions
import GaussianModel.SteinbergRankThree.Frames.TightSystems.JetBundle.Basic
import GaussianModel.SteinbergRankThree.Frames.TightSystems.JetBundle.StackInclusions
import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.SubadditiveMeasures
import GaussianModel.SteinbergRankThree.Surface.FatPointVanishing
import GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Existence.Multiplicity

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {v : S.Var} {X Y : Sys Ω} {T : Frame Ω G P} {E : Profile G} {N A B : Ω.Sub Unit} {C d r t Λ : ℝ}

theorem Polynomial.mul (h : v.Polynomial X) (k : v.Polynomial Y) (x : X.Over v.const v.field) (y : Y.Over v.const v.field) :
    v.Polynomial (X * Y) := fun j => by
  obtain ⟨C, h⟩ := h (j + 1)
  obtain ⟨D, k⟩ := k (j + 1)
  refine ⟨C + D + 1, ?_⟩
  filter_upwards [h, k, tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 : ℝ)] with m h k two
  have p : (0 : ℝ) < m := by linarith
  have l := RankTwoForms.Hybrid.hull_mul_le_mul (Λ := (m : ℝ) ^ (C + (j + 1))) (δ := ((m : ℝ) ^ (j + 1))⁻¹) (x.pow m) (y.pow m) (by positivity)
    (pow_pos p D) (by positivity) (by rwa [div_inv_eq_mul, ← _root_.pow_add])
  rw [← _root_.pow_add, show C + (j + 1) + D = C + D + 1 + j by ring] at l
  grw [mul_pow, l, h]
  calc _ = (m : ℝ) ^ (C + D) * 2 := by field_simp; ring
    _ ≤ _ := by rw [_root_.pow_succ]; gcongr

variable [IsRich Ω]

theorem Setting.hull_eq (R : v.Setting Φ) (x : X.Over R.const R.field) (l : 0 ≤ Λ) : X.hull v.const Λ = X.hull R.const Λ := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  have ⟨n, a, _⟩ := Sys.over_sys.1 x
  rw [Sys.hull_sys, Sys.hull_sys, R.toRationalField.rawHull_eq R.values (R.le n) a l]

theorem Setting.hull_conj (R : v.Setting Φ) (x : X.Over R.const R.field) (l : 0 ≤ Λ) (φ) : (R.conj φ X).hull v.const Λ = X.hull v.const Λ := by
  rw [R.hull_eq x l, R.hull_eq (R.conj_over φ x) l]
  refine Sys.hull_map _ R.le (fun K => ⟨fun c => ⟨_, R.act_const φ⁻¹ c, ?_⟩, fun ⟨_, c, e⟩ => e ▸ R.act_const φ c⟩) x Λ
  rw [← R.act.mul_apply _ _ (R.le c), inv_mul_cancel, R.act.one_apply (R.le c)]

theorem Polynomial.conj (R : v.Setting Φ) (h : v.Polynomial X) (x : X.Over R.const R.field) (φ) : v.Polynomial (R.conj φ X) := fun k =>
  (h k).imp fun _ h => h.mono fun m h => by rwa [← R.conj_pow φ x, R.hull_conj (x.pow m) (by positivity)]

variable [v.Pointed]

end SteinbergRankThree.Surface.Var
