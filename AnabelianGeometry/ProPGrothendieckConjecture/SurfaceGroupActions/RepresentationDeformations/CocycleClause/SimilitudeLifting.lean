import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CoefficientOperators

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
def IsAnalyticFunction₂ (f : X.F) : Prop := ∃ M, ∃ δ < 1, HasGeometricDifferenceBound M δ f
def ActsOnHomomorphismsBy (e : X.E) (S : Matrix X.I X.I ℚ_[p]) : Prop := ∀ f, IsKilledByAugmentationPower ⊤ 2 f → f 1 = 0 → ∀ i, f (X.κ e (X.z i)) = ∑ k, S i k • f (X.z k)
def eu (e : X.E →₀ ℚ_[p]) (f : X.F) : X.F := e.sum fun u r => r • ActionLogarithm u f
def IsBoundedBiderivation₂ (T : X.F → X.F) : Prop := (∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ M f, HasGeometricDifferenceBound M δ f → HasGeometricDifferenceBound (C * M) δ' (T f)) ∧
  (∀ f h, IsAnalyticFunction₂ f → IsAnalyticFunction₂ h → T (f + h) = T f + T h ∧ T (f * h) = T f * h + f * T h) ∧
  (∀ f, IsAnalyticFunction₂ f → (∀ c : ℂ_[p], T (c • f) = c • T f) ∧ T f 1 = 0 ∧ (IsLocallyConstant f → T f = 0) ∧
    ((∀ q, f q ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) → ∀ q, T f q ∈ Set.range (algebraMap ℚ_[p] ℂ_[p]))) ∧
  (∀ (O : Subgroup X.Q) c f, IsOpen (O : Set X.Q) → IsKilledByAugmentationPower O c f → IsKilledByAugmentationPower O c (T f)) ∧
  ∀ (κ : Type) (s : Finset κ) (u v : κ → X.F) f, IsAnalyticFunction₂ f → (∀ k ∈ s, IsAnalyticFunction₂ (u k) ∧ IsAnalyticFunction₂ (v k)) → (∀ x y, f (x * y) = ∑ k ∈ s, u k x * v k y) →
    ∀ x y, T f (x * y) = ∑ k ∈ s, (T (u k) x * v k y + u k x * T (v k) y)
end
def K0 : Prop := ForAllFrattiniTrivialActions fun p _ X => (∀ (f h : X.F) (c : ℂ_[p]), IsAnalyticFunction₂ f → IsAnalyticFunction₂ h → IsAnalyticFunction₂ (f + h) ∧ IsAnalyticFunction₂ (c • f) ∧ IsAnalyticFunction₂ (f * h) ∧ (∀ e, IsAnalyticFunction₂ (f ∘ X.κ e)) ∧ ∀ x y : X.Q, IsAnalyticFunction₂ fun q : X.Q => f (x * q * y)) ∧
  (∀ u : FreeMagma X.E, IsBoundedBiderivation₂ (wd u)) ∧ (∀ w : GeometricWordSpace X, IsBoundedBiderivation₂ (ev w)) ∧ (∀ e : X.E →₀ ℚ_[p], IsBoundedBiderivation₂ (eu e)) ∧ (∀ w w' : GeometricWordSpace X, ∃ v, ∀ f, IsAnalyticFunction₂ f → ev v f = ev w (ev w' f) - ev w' (ev w f)) ∧
  (∀ (w : GeometricWordSpace X) e, ∃ v, ∀ f, IsAnalyticFunction₂ f → ev v f = ev w (eu e f) - eu e (ev w f)) ∧
  (∀ e e' : X.E →₀ ℚ_[p], (∀ u ∈ e.support, u ∈ X.G) → (∀ u ∈ e'.support, u ∈ X.G) → ∃ v, ∀ f, IsAnalyticFunction₂ f → ev v f = eu e (eu e' f) - eu e' (eu e f)) ∧
  (∀ (w : GeometricWordSpace X) e, ∃ v, ∀ f, ev v (f ∘ X.κ e) = ev w f ∘ X.κ e) ∧ ∀ (w w' : GeometricWordSpace X) (c : ℚ_[p]) f, ev (w + c • w') f = ev w f + c • ev w' f
def PadicCharacterCoordinates : Prop := M.ForAllGroupsWithGenerators fun p _ V _ _ g z => ∃ l : Fin g ⊕ Fin g → V →* Multiplicative ℤ_[p], (∀ i, Continuous (l i) ∧ ∀ k, (l i (z k)).toAdd = if i = k then 1 else 0) ∧
  (∀ x : _ → ℤ_[p], ∃ q, ∀ i, (l i q).toAdd = x i) ∧ (∀ f : V →* Multiplicative ℤ_[p], Continuous f → ∀ q, (f q).toAdd = ∑ i, (l i q).toAdd * (f (z i)).toAdd) ∧
  (∀ f : V → ℂ_[p], M.IsPolynomialOfDegreeLt 2 f ∧ f 1 = 0 ↔ ∀ q, f q = ∑ i, ((l i q).toAdd : ℚ_[p]) • f (z i)) ∧
  ∀ D : Subgroup V, IsClosed (D : Set V) → (∀ x y : V, x * y * x⁻¹ * y⁻¹ ∈ D) → ∀ q, ((∀ i, (l i q).toAdd = 0) ∨ (∀ x : V, x ^ p ∈ D) ∧ ∀ i, (p : ℤ_[p]) ∣ (l i q).toAdd) → q ∈ D
def A1 : Prop := ForAllFrattiniTrivialActions fun p _ X => (∀ δ < 1, ∃ δ' < 1, ∃ C, ∀ e M f, HasGeometricDifferenceBound M δ f → HasGeometricDifferenceBound (C * M) δ' (ActionLogarithm e f) ∧ TendstoUniformly
    (fun (k : ℕ) q => ((p : ℂ_[p]) ^ k)⁻¹ * (f (X.κ (e ^ p ^ k) q) - f q)) (ActionLogarithm e f) atTop) ∧ ∀ (O : Subgroup X.Q) c, IsOpen (O : Set X.Q) → (∀ f, IsKilledByAugmentationPower O c f → ∃ M, ∃ δ < 1, HasGeometricDifferenceBound M δ f) ∧
  ∀ f e, IsKilledByAugmentationPower O c f → IsKilledByAugmentationPower O c (ActionLogarithm e f)
def A2 : Prop := ForAllFrattiniTrivialActions fun p _ X => ∀ (O : Subgroup X.Q) c, IsOpen (O : Set X.Q) → ∃ (d : ℕ) (ρ : _) (φ : Fin d → _), TransformsBy ρ φ ∧ LinearIndependent ℚ_[p] φ ∧ (∀ f, IsKilledByAugmentationPower O c f → ∃ x, f = cb φ x) ∧
    ((∀ e, ∀ q ∈ O, X.κ e q ∈ O) → ∀ x, IsKilledByAugmentationPower O c (cb φ x))
def R1 : Prop := M.ForAllGroupsWithGenerators fun p _ V _ _ g z => ∀ (σ n : Type) [Finite σ] [Fintype n] [DecidableEq n] (α β : Fin g → GL n (PS p σ)), rel α β = 1 →
  (∀ i k l I, ‖(Sum.elim α β i).1 k l I‖ ≤ 1 ∧ ‖((Sum.elim α β i).1 - 1) k l 0‖ < 1) → ∃! ρ : V →* Matrix n n (PS p σ),
    (∀ k l I, (Continuous fun q => ρ q k l I) ∧ ∀ q, ‖ρ q k l I‖ ≤ 1 ∧ ‖(ρ q - 1) k l 0‖ < 1) ∧ ∀ i, ρ (z i) = (Sum.elim α β i).1
def SimilitudesLift : Prop := M.ForAllGroupsWithGenerators fun p _ V _ _ g z => ∀ (u v : Fin g → V) (c : ℤ_[p]),
  (∀ l m : V →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p u v l m = c * om p (z ∘ .inl) (z ∘ .inr) l m) →
  (∀ l : V →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ∣ (l (Sum.elim u v i / z i)).toAdd) →
  ∃ κ : MulAut V, Continuous κ ∧ ∀ l : V →* Multiplicative ℤ_[p], Continuous l → ∀ i, l (κ (z i)) = l (Sum.elim u v i)
theorem logarithm_bounds_of_parts (a : A1) (b : A2) : LogarithmConvergenceBounds := fun p _ X => ⟨(a p X).1, fun O c h => ⟨((a p X).2 O c h).1, ((a p X).2 O c h).2, b p X O c h⟩⟩
end ProPGrothendieck.SurfaceGroupOuterActions.A
