import AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Defs

namespace AbsoluteGrothendieck.GoodReductionLogForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord formOrder₂ deg Dv IsRiemannGenus LL WW gen)
noncomputable section

section Any
variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F]
def Val (Q : Place k F) (f : F) (c : k) : Prop := Q.1.valuation (f - algebraMap k F c) < 1
def Tay (Q : Place k F) (u f : F) (A : PowerSeries k) : Prop := ∀ N : ℕ,
  Q.1.valuation (f - Polynomial.aeval u (PowerSeries.trunc N A)) ≤ Q.1.valuation u ^ N
def Tr (σ : RingAut F) (Q Q' : Place k F) : Prop := Q'.1.comap (σ : F ≃+* F).toRingHom = Q.1
def IsEverywhereRegularForm (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] (η : Ω[F⁄k]) : Prop :=
  ∀ (V : Place k F) (t h : F), IsUnif V t → η = h • KaehlerDifferential.D k F t → h ∈ V.1
end Any

section Zero
variable {k : Type} [Field k] [CharZero k] {X : Cv k}
def fm (σ : RingAut X.F) (g : X.F) : X.F := σ g * dx k X.F (σ (algebraMap (RatFunc k) X.F RatFunc.X))
end Zero

section Ser
variable {k : Type} [NontriviallyNormedField k]
def ev (A : PowerSeries k) (a : k) : k := ∑' j : ℕ, PowerSeries.coeff j A * a ^ j
end Ser

section Good
variable {k : Type} [NontriviallyNormedField k] {κ : Type} [Field κ]
structure GoodReductionData₂ (X : Cv k) (Y : Cv κ) where
  O : ValuationSubring X.F
  r : O →+* Y.F
  red : Place k X.F → Place κ Y.F
  onto : Function.Surjective r
  nrm : ∀ c : k, algebraMap k X.F c ∈ O ↔ ‖c‖ ≤ 1
  cst : ∀ (c : k) (h : algebraMap k X.F c ∈ O), ∃ d : κ, r ⟨_, h⟩ = algebraMap κ Y.F d
  cst' : ∀ d : κ, ∃ (c : k) (h : algebraMap k X.F c ∈ O), r ⟨_, h⟩ = algebraMap κ Y.F d
  good : ∃ g : ℕ, IsRiemannGenus k X.F g ∧ IsRiemannGenus κ Y.F g
  div : ∀ (f : O) (D : Dv k X.F), r f ≠ 0 → IsDiv X (f : X.F) D → IsDiv Y (r f) (Finsupp.mapDomain red D)
variable {X : Cv k} {Y : Cv κ} (R : GoodReductionData₂ X Y)
def GoodReductionData₂.Reg (P : Place κ Y.F) (f : X.F) : Prop := ∀ Q : Place k X.F, R.red Q = P → f ∈ Q.1
def GoodReductionData₂.Iso (τ : k ≃+* k) (σ : RingAut X.F) : Prop :=
  Semi (X := X) (Y := X) τ σ ∧ (∀ c : k, ‖τ c‖ = ‖c‖) ∧ ∀ f : X.F, σ f ∈ R.O ↔ f ∈ R.O
def GoodReductionData₂.Bar (σ : RingAut X.F) (s : RingAut Y.F) : Prop :=
  ∀ o o' : R.O, (o' : X.F) = σ (o : X.F) → R.r o' = s (R.r o)
variable [CharZero k]
variable (q : ℕ) [Fact q.Prime]
structure GoodReductionData₂.New (ι : Type) [Fintype ι] where
  s : ι → RingAut X.F
  sb : ι → RingAut Y.F
  ψ : ι → J X →+ J X
  c : ι → ℤ
  N : ℤ
  iso : ∀ i : ι, R.Iso (RingEquiv.refl k) (s i)
  bar : ∀ i : ι, R.Bar (s i) (sb i)
  pull : ∀ i : ι, IsPull (X := X) (Z := X) (s i : X.F ≃+* X.F).toRingHom (ψ i)
  cop : ¬ (q : ℤ) ∣ N
  sqJ : ∀ φ : RationalTateModule q (J X), ∑ i : ι, c i • RationalTateModuleMap q (ψ i) (∑ j : ι, c j • RationalTateModuleMap q (ψ j) φ) = N • ∑ j : ι, c j • RationalTateModuleMap q (ψ j) φ
  sqW : ∀ g ∈ WW (0 : Dv k X.F), ∑ i : ι, c i • fm (s i) (∑ j : ι, c j • fm (s j) g) = N • ∑ j : ι, c j • fm (s j) g
  regularExactDifferential : ∀ f : Y.F, IsEverywhereRegularForm κ (KaehlerDifferential.D κ Y.F f) →
    ∑ i : ι, c i • KaehlerDifferential.D κ Y.F (sb i f) = N • KaehlerDifferential.D κ Y.F f →
    KaehlerDifferential.D κ Y.F f = 0
variable {R q} {ι : Type} [Fintype ι] (U : R.New q ι)
end Good

end
end AbsoluteGrothendieck.GoodReductionLogForms
