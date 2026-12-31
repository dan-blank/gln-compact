import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.QuadraticDecompositionLaw

open NumberField IsDedekindDomain Filter RamanujanSelberg Polynomial
open scoped Classical

namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top

section
variable {k K F : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [Field F] [NumberField F] [Algebra K F]

theorem under_under (w : Pl F) : (w.under (𝓞 K)).under (𝓞 ℚ) = w.under (𝓞 ℚ) := HeightOneSpectrum.ext (Ideal.under_under ..)
theorem deg_tower (w : Pl F) : w.asIdeal.inertiaDeg (𝓞 ℚ) = (w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 ℚ) * w.asIdeal.inertiaDeg (𝓞 K) :=
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  Ideal.inertiaDeg_tower ..
theorem ev_up {P : Pl k → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ w : Pl K in cofinite, P (w.under (𝓞 k)) :=
  ((Descent.degs K).up _ ((Descent.degs k).down _ h)).mono fun w hw => hw _ (under_under w)
theorem Lift.trans {α : Sys ℚ} {β : Sys K} {γ : Sys F} (h : Lift α β) (h' : Lift β γ) : Lift α γ := by
  filter_upwards [ev_up (K := F) h, h'] with w a b e
  rw [deg_tower (K := K), mul_eq_one] at e
  rw [b e.2, a e.1, under_under]
end

end GeneralLinearForms.NoTransfers
