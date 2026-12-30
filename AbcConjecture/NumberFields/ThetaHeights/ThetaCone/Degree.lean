module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaCone.FractionField
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Forms

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g : ℕ}

theorem IsFractionOfDegree.mul {d e : ℕ} {x y : BaseField g} (hx : IsFractionOfDegree d x)
    (hy : IsFractionOfDegree e y) : IsFractionOfDegree (d + e) (x * y) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hxe⟩ := hx
  obtain ⟨e₂, P', Q', hQ', hP', hQf', hye⟩ := hy
  refine ⟨e₁ + e₂, P * P', Q * Q', mul_ne_zero hQ hQ', ?_, hQf.mul hQf', ?_⟩
  · convert hP.mul hP' using 1
    omega
  · rw [map_mul, map_mul, ← hxe, ← hye]
    ring

theorem IsFractionOfDegree.add {d : ℕ} {x y : BaseField g} (hx : IsFractionOfDegree d x)
    (hy : IsFractionOfDegree d y) : IsFractionOfDegree d (x + y) := by
  obtain ⟨e₁, P, Q, hQ, hP, hQf, hxe⟩ := hx
  obtain ⟨e₂, P', Q', hQ', hP', hQf', hye⟩ := hy
  refine ⟨e₁ + e₂, P * Q' + P' * Q, Q * Q', mul_ne_zero hQ hQ', ?_, hQf.mul hQf', ?_⟩
  · refine IsFormOfDegree.add ?_ ?_
    · convert hP.mul hQf' using 1
      omega
    · convert hP'.mul hQf using 1
      omega
  · rw [map_add, map_mul, map_mul, map_mul, ← hxe, ← hye]
    ring

end AbcNumberFields.ThetaHeights
