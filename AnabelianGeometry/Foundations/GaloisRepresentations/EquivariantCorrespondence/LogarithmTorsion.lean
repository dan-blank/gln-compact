import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.DivisionSequences
import AnabelianGeometry.Foundations.RigidGeometry.FormalLogarithm.DiscRestriction
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
theorem log_eq_zero_of_prime_pow_torsion (hN1 : N1) (hN3 : N3) {l : ℕ} {K : Type} [NormedCommRing K] (C : Ce K) (hQl : C.IsScaledPrimeInvertible l)
    (L : C.Q → K) (hLo : C.Lo l L) (g : C.Q) (hg : g ∈ C.G 1) (m : ℕ) (hm : (l ^ m) • g = 0) : L g = 0 := by
  obtain ⟨hN1a, hN1b, hN1c⟩ := hN1 K C
  obtain ⟨hN3a, -, -⟩ := hN3 l K C hQl
  have hum := C.um
  have : IsUltrametricDist K := hum.1
  obtain ⟨z, hz, hz1, -, rfl⟩ := ((hN1c 1 zero_le_one).1 g).1 hg
  set u := 1 + z
  have hU : U1 u := by show ‖1 + z - 1‖ < 1; simpa using hz1
  have hunit : ∀ v : K, U1 v → IsUnit v := fun v hv => by
    obtain ⟨w, -, hw, -⟩ := hN1a v hv; exact ⟨⟨v, w, hw, by rw [mul_comm]; exact hw⟩, rfl⟩
  have honeUnitMul : ∀ v w : K, U1 v → U1 w → U1 (v * w) := by
    intro v w hv hw
    have hwn : ‖w‖ ≤ 1 := by
      have : w = 1 + (w - 1) := by ring
      rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hum.2.2.1 hw.le)
    show ‖v * w - 1‖ < 1
    have : v * w - 1 = (v - 1) * w + (w - 1) := by ring
    rw [this]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hw)
    refine lt_of_le_of_lt (norm_mul_le _ _) ?_
    calc ‖v - 1‖ * ‖w‖ ≤ ‖v - 1‖ * 1 := mul_le_mul_of_nonneg_left hwn (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hv
  have hUpow : ∀ n : ℕ, U1 (u ^ n) := by
    intro n; induction n with
    | zero => show ‖u ^ 0 - 1‖ < 1; simp
    | succ n ih => rw [pow_succ]; exact honeUnitMul _ _ ih hU
  have hcl0 : C.cl 1 = 0 := by
    have h := (hN1b 1 1 isUnit_one isUnit_one).1
    rw [mul_one] at h
    exact add_eq_left.mp h.symm
  have hclpow : ∀ n : ℕ, n • C.cl u = C.cl (u ^ n) := by
    intro n; induction n with
    | zero => rw [zero_smul, pow_zero, hcl0]
    | succ n ih => rw [succ_nsmul, ih, pow_succ, (hN1b _ _ (hunit _ (hUpow n)) (hunit _ hU)).1]
  have hlopow : ∀ n : ℕ, lo l (u ^ n) = n • lo l u := by
    intro n; induction n with
    | zero =>
      rw [pow_zero, zero_smul]
      have h := (hN3a 1 (by show ‖(1 : K) - 1‖ < 1; simp)).2.2.2.2 1 (by show ‖(1 : K) - 1‖ < 1; simp)
      rw [mul_one] at h
      exact add_eq_left.mp h.symm
    | succ n ih => rw [pow_succ, (hN3a _ (hUpow n)).2.2.2.2 u hU, ih, succ_nsmul]
  rw [hclpow] at hm
  have h0 : C.cl (u ^ l ^ m) = C.cl 1 := by rw [hm, hcl0]
  obtain ⟨x, hxA, y, hyB, hx, hy, hxy⟩ := ((hN1b _ _ (hunit _ (hUpow _)) isUnit_one).2).1 h0
  rw [one_mul] at hxy
  have hA : C.h (lo l x) = 0 := by
    have hloA := (hN3a x hx).2.2.1 hxA
    obtain ⟨hs, -, -, hA', -, -, hab, -, -⟩ := C.sp (lo l x)
    have ha := hA'.1 hloA
    have hb : C.b (lo l x) = 0 := by
      have := (C.sp (lo l x)).2.2.2.2.2.2.2.1; rwa [ha] at this
    rw [ha, hb, add_zero] at hs
    exact (add_eq_left).mp hs
  have hB : C.h (lo l y) = 0 := ((C.sp (lo l y)).2.2.2.2.1.1 ((hN3a y hy).2.2.2.1 hyB)).1
  have hsum : (l ^ m) • C.h (lo l u) = 0 := by
    rw [← map_nsmul, ← hlopow, hxy, (hN3a x hx).2.2.2.2 y hy, map_add, hA, hB, add_zero]
  rw [hLo u hU]
  have hnorm : ∀ n : ℕ, ∀ w : K, ‖((l : K) ^ n) * w‖ = ‖w‖ / (l : ℝ) ^ n := by
    intro n; induction n with
    | zero => intro w; simp
    | succ n ih => intro w; rw [pow_succ, mul_assoc, ih, hQl.2.2, pow_succ', div_div]
  rw [nsmul_eq_mul, Nat.cast_pow] at hsum
  have h1 : ‖((l : K) ^ m) * C.h (lo l u)‖ = 0 := by rw [hsum, norm_zero]
  rw [hnorm] at h1
  have hl0 : (0 : ℝ) < (l : ℝ) ^ m := pow_pos (by exact_mod_cast hQl.1.pos) m
  exact norm_eq_zero.mp ((div_eq_zero_iff.mp h1).resolve_right hl0.ne')

end PadicSections.G.LocalCurveModels
