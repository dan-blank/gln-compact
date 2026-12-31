import AnabelianGeometry.Foundations.Algebra.RamifiedWittVectors.Digits

namespace PadicSections.G.RamifiedWittReduction

noncomputable section

open PadicSections.G.RamifiedWittVectors TensorProduct

variable (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ)

theorem ramifiedTeichmuller_mul {k : Type} [CommRing k] (a b : k) : tc p E (a * b) = tc p E a * tc p E b := by
  simp only [tc, map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem ramifiedTeichmuller_one {k : Type} [CommRing k] : tc p E (1 : k) = 1 := by
  simp only [tc, map_one]; rfl

theorem ramifiedTeichmuller_zero {k : Type} [CommRing k] : tc p E (0 : k) = 0 := by
  simp only [tc, WittVector.teichmuller_zero, TensorProduct.zero_tmul]

section rd
variable {k : Type} [CommRing k] (h3 : ∀ x, ∃! a : k, pw p E k ∣ x - tc p E a)
  (h4 : ∀ a b : k, pw p E k ∣ tc p E (a + b) - tc p E a - tc p E b)


def rd : RamifiedWittVector p E k →+* k where
  toFun x := (h3 x).choose
  map_one' := (h3 1).unique (h3 1).choose_spec.1 (by rw [ramifiedTeichmuller_one, sub_self]; exact dvd_zero _)
  map_mul' x y := by
    refine (h3 (x * y)).unique (h3 (x * y)).choose_spec.1 ?_
    have hx := (h3 x).choose_spec.1
    have hy := (h3 y).choose_spec.1
    rw [ramifiedTeichmuller_mul]
    have : x * y - tc p E (h3 x).choose * tc p E (h3 y).choose =
      x * (y - tc p E (h3 y).choose) + tc p E (h3 y).choose * (x - tc p E (h3 x).choose) := by ring
    rw [this]; exact dvd_add (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)
  map_zero' := (h3 0).unique (h3 0).choose_spec.1 (by rw [ramifiedTeichmuller_zero, sub_self]; exact dvd_zero _)
  map_add' x y := by
    refine (h3 (x + y)).unique (h3 (x + y)).choose_spec.1 ?_
    have hx := (h3 x).choose_spec.1
    have hy := (h3 y).choose_spec.1
    have h := h4 (h3 x).choose (h3 y).choose
    have : x + y - tc p E ((h3 x).choose + (h3 y).choose) = (x - tc p E (h3 x).choose) + (y - tc p E (h3 y).choose) -
      (tc p E ((h3 x).choose + (h3 y).choose) - tc p E (h3 x).choose - tc p E (h3 y).choose) := by ring
    rw [this]; exact dvd_sub (dvd_add hx hy) h

end rd

end

end PadicSections.G.RamifiedWittReduction
