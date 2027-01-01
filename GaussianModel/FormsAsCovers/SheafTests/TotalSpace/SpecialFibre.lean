import GaussianModel.FormsAsCovers.Period.FarTests
import GaussianModel.FormsAsCovers.SheafTests.HeckeRecurrence.FormalSheafVanishing

namespace FormsAsCovers.Tests.Box
open Filter Space Sheaves

variable {P P' : Type} {i : P' → P} {Y : Space P} {T : Sheaves P} {T' : Sheaves P'} {S Z Z' U V D : P → ℝ} {ρ : T.Ob → T'.Ob} {a c : ℝ}

variable (i T T' S ρ) in
structure Local : Prop extends Period.Restricts i T T' S ρ where
  kills {U : P → ℝ} {M : T.Ob} : T.LiesOn S M → T.Kills U M → T'.Kills (U ∘ i) (ρ M)
  cone {U : P → ℝ} {M : T.Ob} : T.Eff U → T.LiesOn S M → ρ (T.cone U M) = T'.cone (U ∘ i) (ρ M)
  mass : ∃ c ≥ 0, ∀ M, T.LiesOn S M → T'.mass (ρ M) ≤ c * T.mass M

theorem test_cone (f : T.Flat S V) (p : 0 ≤ V) {t M} (k : T.IsTest (T.LiesOn S) a t) (m : T.LiesOn S M) : t (T.cone V M) = 0 := by
  linarith [f.neg.test_twist k m, k.additive (T.ext_cone ⟨f.div, p⟩ M) ((thick_liesOn _).twist _ m) m ((thick_liesOn _).cone ⟨f.div, p⟩ m)]

variable (Y Z Z') in
structure Legs : Prop where
  div : Z ∈ Y.Div
  div' : Z' ∈ Y.Div
  nonneg : 0 ≤ Z
  nonneg' : 0 ≤ Z'
  flat : Y.FlatOn {p | 0 < (Z ⊓ Z') p} Z
  flat' : Y.FlatOn {p | 0 < (Z ⊓ Z') p} Z'

end FormsAsCovers.Tests.Box
