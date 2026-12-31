import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.Main
import AnabelianGeometry.ProPGrothendieckConjecture.Statement

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
structure HyperbolicMarkedExtension (p : ℕ) [Fact p.Prime] (g n : ℕ) where
  (B F E : Type)
  [b1 : Group B] [b2 : TopologicalSpace B] [b3 : Pf B] [f1 : Group F] [f2 : TopologicalSpace F] [f3 : Pf F] [e1 : Group E] [e2 : TopologicalSpace E] [e3 : Pf E]
  χ : B →* ℤ_[p]ˣ
  M : Mx χ g n F E
  hy : 2 < 2 * g + n
  ct : Continuous χ
attribute [instance] HyperbolicMarkedExtension.b1 HyperbolicMarkedExtension.b2 HyperbolicMarkedExtension.b3 HyperbolicMarkedExtension.f1 HyperbolicMarkedExtension.f2 HyperbolicMarkedExtension.f3 HyperbolicMarkedExtension.e1 HyperbolicMarkedExtension.e2 HyperbolicMarkedExtension.e3
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} (X : HyperbolicMarkedExtension p g n)
structure Up where
  (P E : Type)
  [p1 : Group P] [p2 : TopologicalSpace P] [p3 : Pf P] [e1 : Group E] [e2 : TopologicalSpace E] [e3 : Pf E]
  A : AddedCusp X.M (MonoidHom.id X.E) P E
attribute [instance] Up.p1 Up.p2 Up.p3 Up.e1 Up.e2 Up.e3
abbrev Up.fo {X : HyperbolicMarkedExtension p g n} (U : Up X) : HyperbolicMarkedExtension p g (n + 1) :=
  { B := X.E, F := U.P, E := U.E, χ := _, M := U.A.N, hy := X.hy.trans (by omega), ct := X.ct.comp X.M.π.continuous }
def HyperbolicMarkedExtension.HasInfiniteOrderExponent : Prop := ∃ x, ¬ IsOfFinOrder (X.χ x)
def HyperbolicMarkedExtension.ConjugateByFibre {A : Type} (α β : A → X.E) : Prop := ∃ q, ∀ a, α a = X.M.j q * β a * (X.M.j q)⁻¹
def IsTrivialOrCuspidal {F : Type} [Group F] [TopologicalSpace F] (S : CuspidalExtension.ProPSurfaceGroup p g n F) (q : F) : Prop := q = 1 ∨ ∃ i t, IsConj (S.c i t) q
variable (D : Subgroup X.E)
def HyperbolicMarkedExtension.IsGeometricSubgroup : Prop := D.Normal ∧ IsClosed (D : Set X.E) ∧ (∀ q, X.M.j q ∈ D) ∧ ∀ d ∈ D, X.χ (X.M.π d) = 1
def HyperbolicMarkedExtension.HasFinitelyGeneratedFibreAction : Prop := ∃ Y : Finset X.E, (Y : Set X.E) ⊆ D ∧ D ≤ (Subgroup.closure Y ⊔ D ⊓ Subgroup.centralizer (Set.range X.M.j)).topologicalClosure
def HyperbolicMarkedExtension.FiniteOrbitTrivialOrCuspidal : Prop := ∀ (q : X.F) (H : Subgroup X.E), H.relIndex D ≠ 0 → (∀ d ∈ H, X.ConjugateByFibre (fun _ : Unit => d * X.M.j q * d⁻¹) fun _ => X.M.j q) → IsTrivialOrCuspidal X.M.S q
def HyperbolicMarkedExtension.Fr : Prop := X.HasInfiniteOrderExponent ∧ X.IsGeometricSubgroup D ∧ X.HasFinitelyGeneratedFibreAction D ∧ X.FiniteOrbitTrivialOrCuspidal D
def HyperbolicMarkedExtension.IsZariskiDenseInSymplectic : Prop := ∃ l : Fin g ⊕ Fin g → X.F →ₜ* Multiplicative ℤ_[p], (∀ k i, (l k (Sum.elim X.M.S.a X.M.S.b i)).toAdd = if i = k then 1 else 0) ∧
  ∀ f : MvPolynomial ((Fin g ⊕ Fin g) × (Fin g ⊕ Fin g)) ℚ_[p],
    (∀ e ∈ D, ∀ c : X.F → X.F, (∀ x, X.M.j (c x) = e * X.M.j x * e⁻¹) → f.eval (fun x => ((l x.2 (c (Sum.elim X.M.S.a X.M.S.b x.1))).toAdd : ℚ_[p])) = 0) →
    ∀ A ∈ Matrix.symplecticGroup (Fin g) ℚ_[p], f.eval (fun x => A x.1 x.2) = 0
end
end ProPGrothendieck.MarkedExtensions₂
