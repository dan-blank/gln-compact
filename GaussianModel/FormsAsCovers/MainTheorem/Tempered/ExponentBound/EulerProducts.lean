import Mathlib

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Quarter

open NumberField Module Complex Filter Topology Finset
open scoped Classical ComplexOrder

local notation "Place" E:max => IsDedekindDomain.HeightOneSpectrum (𝓞 E)

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {σ : ℝ} {s : ℂ} {a : Place E → ℂ}

abbrev PlaceNorm₄ (v : Place E) : ℕ := v.asIdeal.absNorm

theorem one_lt (v : Place E) : 1 < PlaceNorm₄ v := NumberField.HeightOneSpectrum.one_lt_absNorm v

@[fun_prop] theorem differentiable_term (x : ℂ) (v : Place E) : Differentiable ℂ fun s : ℂ => x / (PlaceNorm₄ v : ℂ) ^ s :=
  have ne : (PlaceNorm₄ v : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (one_lt v).ne_bot
  (differentiable_const x).div (differentiable_id.const_cpow (.inl ne)) fun _ => cpow_ne_zero_iff.2 (.inl ne)

end FormsAsCovers.Summit.Tempered.Quarter
