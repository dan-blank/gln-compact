import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.LevelData
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.InteriorAlongRays.PolytopeHypotheses
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.ThetaHalves

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Whole
open Grand Grand.Limit Filter Topology Far.Halves Polytopes
variable {P₀ P ι : Type} [Divisors P] {d₀ d₁ d : ℕ} {X : Summit.Model P d}

theorem eventually_effective {l : Filter ι} {A : ι → P → ℝ} {B U Z : P → ℝ} {K : ℝ} (h : X.ExcessTendstoZero Z l A fun _ => B) (a : ∀ i, IsConvex (A i)) (b : IsConvex B)
    (z : IsConvex Z) (Z0 : 0 ≤ Z) (big : X.IsBig U) (K0 : 0 ≤ K) (le : B ≤ K • U) :
    ∀ᶠ i in l, ∃ N ≥ (0 : ℝ), ∀ t > (0 : ℝ), X.Effective (t • (B + (d + 1) • (U + N • Z) - A i ⊔ B)) := by
  refine (h.vol_le a (fun _ => b) z big (θ := (2 * (K + 2) ^ d)⁻¹) (by positivity)).mono fun i k => ((eventually_ge_atTop 0).and k).exists.imp fun N ⟨N0, k⟩ => ⟨N0, fun t p => ?_⟩
  have q : IsConvex (U + N • Z) := Divisors.add_mem big.convex (Divisors.smul_mem N0 z)
  have pos := big.pos.trans_le ((Summit.Model.Effective.of_nonneg (X := X) (by simpa using smul_nonneg N0 Z0)).vol_le big.convex q)
  replace le : B ≤ K • (U + N • Z) := le.trans (smul_le_smul_of_nonneg_left (le_add_of_nonneg_right (smul_nonneg N0 Z0)) K0)
  replace k := k _ q
  generalize U + N • Z = V at *
  have up := (Summit.Model.Effective.of_nonneg (X := X) (w := (K + 2) • V - (B + V + V)) ((sub_nonneg.2 le).trans_eq (by module))).vol_le
    (Divisors.add_mem (Divisors.add_mem b q) q) (Divisors.smul_mem (by positivity) q)
  have c := Divisors.sup_mem (a i) b
  refine (Summit.Model.Effective.of_vol (Divisors.smul_mem p.le c) (Divisors.smul_mem p.le b) (Divisors.smul_mem p.le q) ?_).mono
    ((sub_le_sub_left (le_posPart _) _).trans_eq (by module))
  rw [sup_of_le_left (smul_le_smul_of_nonneg_left le_sup_right p.le), ← smul_add, ← smul_add, X.vol_smul (Divisors.add_mem c q) p.le,
    X.vol_smul (Divisors.add_mem b q) p.le, X.vol_smul q p.le, ← mul_add]
  rw [X.vol_smul q (by positivity)] at up
  gcongr; grw [k, up]; gcongr; field_simp; norm_num

section
variable [Divisors P₀] {X₀ : Summit.Model P₀ d₀} {X₁ : Summit.Model P₀ d₁} {π : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} (half : Half X₁ X π) (f : X₀.Hom X π)
include f

theorem eventually_below {l : Filter ι} {A : ι → P₀ → ℝ} {Q Z : P₀ → ℝ} {k a : ℝ} (h : X₀.ExcessTendstoZero Z l A fun _ => Q) (c : ∀ i, IsConvex (A i)) (q : IsConvex Q)
    (z : IsConvex Z) (Z0 : 0 ≤ Z) (mem : π Z ∈ half.cone) (k0 : 0 ≤ k) (big : X₀.IsBig (Q + k • Z)) (one : 1 < a) : ∀ᶠ i in l, half.Below (π (A i ⊔ Q)) (a • π Q) := by
  obtain ⟨x, p, rfl⟩ : ∃ x > (0 : ℝ), a = 1 + (d₀ + 1) * x := ⟨(a - 1) / (d₀ + 1), div_pos (sub_pos.2 one) (by positivity), by field_simp; ring⟩
  refine (eventually_effective h c q z Z0 (big.smul p) (inv_pos.2 p).le (by rw [inv_smul_smul₀ p.ne']; exact le_add_of_nonneg_right (smul_nonneg k0 Z0))).mono
    fun i ⟨N, N0, e⟩ t t0 => ⟨(t * (d₀ + 1) * (x * k + N)) • π Z, half.cone.smul_mem (by positivity) mem, ((e t t0).pull f).mono (le_of_eq ?_)⟩
  simp only [map_smul, map_sub, map_add, map_nsmul]; module
end

variable {P₀ : Type} {n d₀ : ℕ} [HasField n] [NeZero n] [Graph.Meets d₀ P₀] {X₀ : Summit.Model P₀ (d₀ + 1)} {X₁ : Summit.Model P₀ d₁} {π : (P₀ → ℝ) →ₗ[ℝ] P → ℝ}
  (half : Half X₁ X π) (f : X₀.Hom X π) {χ : P₀ → Chain n} (h : IsShtukas X₀ χ) (Θ : Thetas n) {H : (convex P).Convex}
include h

theorem eventually_big : ∀ᶠ j in atTop, ∃ k ≥ (0 : ℝ), X₀.IsBig (Θ.Q χ j + k • legs χ) := by
  obtain ⟨v, p, t⟩ := h.exists_volume Θ
  exact (t.eventually_const_lt p).mono fun j l => ((eventually_gt_atTop 0).and ((h.tendsto_vol _).eventually_const_lt l)).exists.imp fun k ⟨z, l⟩ =>
    ⟨z.le, Divisors.add_mem (Θ.isHull h.units j).convex (Divisors.smul_mem z.le h.convex_legs), add_nonneg (Θ.Q_nonneg χ j) (smul_nonneg z.le (legs_nonneg χ)),
      (div_pos_iff_of_pos_right (by positivity)).1 l⟩

end FormsAsCovers.Summit.Robustness.Whole
