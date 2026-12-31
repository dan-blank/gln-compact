import AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.Main

namespace AbsoluteGrothendieck.ReductionOfPlaces
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus LL dm)
open AbsoluteGrothendieck.ClassGroupPTorsion.C (poleDivisor₇)
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv RankOneReductionValuation J IsDiv IsReductionOfDivisorClasses)
open AbsoluteGrothendieck.GoodReductionLogForms (Val)
noncomputable section

section Defs
variable {k : Type} [Field k] {κ : Type} [Field κ]
structure ReductionValuationRing (X : Cv k) (Y : Cv κ) where
  O : ValuationSubring X.F
  r : O →+* Y.F
  onto : Function.Surjective r
  cst : ∀ (c : k) (h : algebraMap k X.F c ∈ O), ∃ d : κ, r ⟨_, h⟩ = algebraMap κ Y.F d
  cst' : ∀ d : κ, ∃ (c : k) (h : algebraMap k X.F c ∈ O), r ⟨_, h⟩ = algebraMap κ Y.F d
variable {X : Cv k} {Y : Cv κ}
variable (R : ReductionValuationRing X Y)
def ReductionValuationRing.Good (_ : ReductionValuationRing X Y) : Prop := ∃ g : ℕ, IsRiemannGenus k X.F g ∧ IsRiemannGenus κ Y.F g
def ReductionValuationRing.Reg : Prop :=
  (∃ h : algebraMap (RatFunc k) X.F RatFunc.X ∈ R.O, R.r ⟨_, h⟩ = algebraMap (RatFunc κ) Y.F RatFunc.X) ∧
    Module.finrank (RatFunc κ) Y.F = Module.finrank (RatFunc k) X.F
def Fn (k : Type) [Field k] {F : Type} [Field F] [Algebra k F] (s φ : F) : Prop :=
  ∀ Q : Place k F, s ∈ Q.1 → φ ∈ Q.1
variable [IsAlgClosed k] [IsAlgClosed κ]
def ReductionValuationRing.KeepsDegree (s : R.O) : Prop := Transcendental κ (R.r s) ∧ deg (poleDivisor₇ κ (R.r s)) = deg (poleDivisor₇ k (s : X.F))
end Defs

section Cuts
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {κ : Type} [Field κ] [IsAlgClosed κ] {X : Cv k} {Y : Cv κ}
  (R : ReductionValuationRing X Y)
def Crd_Cut : Prop := (∀ o : R.O, R.r o ≠ 0 → (o : X.F)⁻¹ ∈ R.O) ∧
  ∀ (ι : Type) (b : ι → R.O), LinearIndependent κ (fun i : ι => R.r (b i)) →
    LinearIndependent k (fun i : ι => (b i : X.F)) ∧ ∀ (t : Finset ι) (x : ι → k),
      ∑ i ∈ t, x i • (b i : X.F) ∈ R.O → ∀ i ∈ t, algebraMap k X.F (x i) ∈ R.O
def ExistsBasisWithReducedBasis : Prop := ∀ s : R.O, R.KeepsDegree s → ∃ (N : ℕ) (u : Fin N → R.O),
  LinearIndependent κ (fun p : ℕ × Fin N => R.r (s ^ p.1 * u p.2)) ∧
  ∀ f : X.F, ∃ (d : k[X]) (h : aeval (s : X.F) d ∈ R.O) (q : Fin N → k[X]), R.r ⟨_, h⟩ ≠ 0 ∧
    aeval (s : X.F) d * f = ∑ i : Fin N, aeval (s : X.F) (q i) * (u i : X.F)
def ExistsOrthonormalBasis : Prop := ∀ W : Submodule k X.F, FiniteDimensional k W → ∃ b : Fin (Module.finrank k W) → R.O,
  LinearIndependent κ (fun i : Fin (Module.finrank k W) => R.r (b i)) ∧
  Submodule.span k (Set.range fun i : Fin (Module.finrank k W) => (b i : X.F)) = W
def On_Cut : Prop := ∀ s : R.O, R.KeepsDegree s → ExistsOrthonormalBasis R
def Int_Cut : Prop := ∀ s φ : R.O, R.KeepsDegree s → Fn k (s : X.F) (φ : X.F) → Fn κ (R.r s) (R.r φ) ∧
  ∀ (Q : Place k X.F) (a c : k), algebraMap k X.F a ∈ R.O → Val Q (s : X.F) a → Val Q (φ : X.F) c →
    algebraMap k X.F c ∈ R.O
def Onto_Cut : Prop := ∀ s : R.O, R.Good → R.KeepsDegree s →
  (∃ h : (s : X.F)⁻¹ ∈ R.O, R.KeepsDegree ⟨_, h⟩) ∧
  (∀ (n : ℕ) (o : R.O), (o : X.F) ∈ LL (n • poleDivisor₇ k (s : X.F)) → R.r o ∈ LL (n • poleDivisor₇ κ (R.r s))) ∧
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ y ∈ LL (n • poleDivisor₇ κ (R.r s)),
    ∃ o : R.O, (o : X.F) ∈ LL (n • poleDivisor₇ k (s : X.F)) ∧ R.r o = y
end Cuts

end
end AbsoluteGrothendieck.ReductionOfPlaces
