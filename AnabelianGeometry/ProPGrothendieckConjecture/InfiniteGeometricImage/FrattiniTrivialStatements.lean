import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleCaseStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter MvPowerSeries Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
open scoped MvPowerSeries.WithPiTopology
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (k s t : MulAut Q) (H U O : Subgroup Q)
def IsFrattiniTrivial : Prop := Continuous k ∧ ∀ f : Q → ZMod p, IsZeroExtendedHom ⊤ f → f ∘ k = f
def IsOpenInvariant : Prop := IsOpen (U : Set Q) ∧ ∀ y, k y ∈ U ↔ y ∈ U
def IsNormalIn : Prop := O ≤ U ∧ U ≤ Subgroup.normalizer (O : Set Q)
def tr : ℂ_[p] := LinearMap.trace _ _ (Classical.epsilon fun A : Module.End ℂ_[p] (Submodule.span ℂ_[p] {l : Q → ℂ_[p] | IsZeroExtendedHom U l}) => ∀ l, (A l).1 = l.1 ∘ k)
def PowerFixedForms : Set (Q → ℤ_[p]) := {l | IsZeroExtendedHom U l ∧ ∃ n ≠ 0, l ∘ ⇑(k ^ (n : ℕ)) = l}
def nx : Subgroup Q := Subgroup.closure {y ∈ U | ∀ l ∈ PowerFixedForms p t U, ∀ n ≠ 0, ∀ P : ℤ_[p][X], aeval (LinearMap.funLeft ℤ_[p] ℤ_[p] (s ^ (n : ℕ)) : Module.End _ _) P l = 0 →
  (∀ z : ℂ_[p], IsOfFinOrder z → P.eval₂ (zC p) z ≠ 0) → (p : ℤ_[p]) ∣ l y}
variable {p}
def IsNormOfForm (l l' : Q → ℤ_[p]) : Prop := IsZeroExtendedHom U l ∧ IsZeroExtendedHom O l' ∧ ∀ z, (∀ y ∈ U, y⁻¹ * z * y ∈ O) → l z = AbsoluteGrothendieck.SurfaceGroupFreeCover.cor U O l' z
end
def ForallCommutingPairs (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), MulAut Y.Q → MulAut Y.Q → Prop) : Prop := ForallSurfaceGroups fun p _ Y => ∀ s t q, HasMultiplier₂ s q → ¬ IsOfFinOrder q → HasMultiplier₂ t 1 → Commute s t → IsFrattiniTrivial p s → IsFrattiniTrivial p t → T p Y s t
def IntersectionNumbers : Prop := ForallSurfaceGroups fun p _ Y => ∃ I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p], ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → (∀ l, IsZeroExtendedHom U l ↔ ∃ y ∈ U, I U y = l) ∧ (∀ y z, I U y z = -I U z y) ∧ (∀ k q, HasMultiplier₂ k q → IsOpenInvariant k U → ∀ y z, I U (k y) (k z) = q * I U y z) ∧
  (∀ O ≤ U, IsOpen (O : Set Y.Q) → ∀ y ∈ O, IsNormOfForm U O (I U y) (I O y)) ∧ ∀ h (a b : Fin h → U), IsProPSurfaceGroup p a b → ∃ e : ℤ_[p]ˣ, ∀ y z, I U y z = e * ∑ i, (I U y (a i) * I U z (b i) - I U y (b i) * I U z (a i))
def T1 : Prop := ForallCommutingPairs fun p _ Y s t => ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → IsOpen (nx p s t V : Set Y.Q) ∧ nx p s t V < V ∧ (∀ W ≤ V, IsOpen (W : Set Y.Q) → nx p s t W ≤ nx p s t V) ∧
  (∀ k ∈ Subgroup.closure {s, t} ⊔ In Y, IsOpenInvariant k V → IsOpenInvariant k (nx p s t V)) ∧ ∀ A B : Subgroup Y.Q, AbsoluteGrothendieck.SurfaceGroupFreeCover.IndexPCharacterChain p (nx p s t V) A V → B = nx p s t (nx p s t V) → AbsoluteGrothendieck.SurfaceGroupFreeCover.IndexPCharacterChain p B A (nx p s t V)
end ProPGrothendieck.SO.C
