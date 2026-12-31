import ArtinConjecture.GaloisFields.Statements.AutomorphicForms.FormsAndMeasures
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Complex MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGalois.AutZ
structure MainTheoremSetting where
  p : ℕ
  [hp : Fact p.Prime]
  p5 : 5 ≤ p
  j : ℂ ≃+* ℂ_[p]
  E : Type
  [fE : Field E]
  [nE : NumberField E]
  iE : E →+* ℂ
  split : Split j.toRingHom iE
  Ω : ℂ_[p]
  per : IsKatzPeriod j.toRingHom iE Ω
  L : LL
attribute [instance] MainTheoremSetting.hp MainTheoremSetting.fE MainTheoremSetting.nE
namespace MainTheoremSetting
variable (X : MainTheoremSetting) {K K₁ : Type} [Field K] [NumberField K] [Algebra X.E K] [Field K₁] [NumberField K₁] [Algebra X.E K₁]
abbrev J : ℂ →+* ℂ_[X.p] := X.j.toRingHom
abbrev Fn (S : Finset (RamanujanSelberg.Pl K)) := C(Ray S, ℂ_[X.p])
end MainTheoremSetting
def herm {N : ℕ} (d : Fin N → ℝ) (z : {q : Fin N × Fin N // q.1 < q.2} → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b => if h : a < b then z ⟨(a, b), h⟩ else if h' : b < a then star (z ⟨(b, a), h'⟩) else d a
def minor {N : ℕ} (u : Matrix (Fin N) (Fin N) ℂ) (i : ℕ) : ℂ :=
  (Matrix.of fun a b : Fin N => if a.val < i ∧ b.val < i then u a b else if a = b then 1 else 0).det
def ArchimedeanIntegralFormula : Prop := ∀ (N : ℕ) (k : Fin N → ℤ), StrictAnti k → ∃ c : ℝ, ∀ s : ℂ, c < s.re →
  ∫ x in {x : (Fin N → ℝ) × ({q : Fin N × Fin N // q.1 < q.2} → ℂ) | (herm x.1 x.2).PosDef},
    (∏ i : Fin N, (minor (herm x.1 x.2) (i + 1) / minor (herm x.1 x.2) i) ^ (k i + i.val : ℤ)) *
      (herm x.1 x.2).det ^ (s - N) * cexp (-(herm x.1 x.2).trace) =
    (Real.pi : ℂ) ^ (N * (N - 1) / 2) * ∏ i, Gamma (s + k i)
end ArtinGalois.AutZ
