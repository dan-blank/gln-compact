import AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.Defs
import ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.GoodReductionLogForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences PowerSeries Filter Topology
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord formOrder₂ deg Dv IsRiemannGenus LL WW gen)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
noncomputable section

section Any
variable {k : Type} [Field k] [IsAlgClosed k] (X : Cv k)
def PicardGroupStatement : Prop := (∀ x : J X, ∃ E : Dv k X.F, Rep x E) ∧
  (∀ (x y : J X) (E E' : Dv k X.F), Rep x E → Rep y E' →
    Rep (x + y) (E + E') ∧ Rep (-x) (-E) ∧ (x = y ↔ ∃ f : X.F, IsDiv X f (E - E'))) ∧
  (∀ (x : J X) (E D : Dv k X.F) (f : X.F), Rep x E → IsDiv X f D → Rep x (E + D)) ∧
  (∀ (x : J X) (E : Dv k X.F) (n : ℤ), Rep x E → Rep (n • x) (n • E)) ∧
  (∀ (x : J X) (E : Dv k X.F) (n : ℕ), Rep x E → (n • x = 0 ↔ ∃ f : X.F, IsDiv X f (-(n • E)))) ∧
  (∀ f : X.F, f ≠ 0 → ∃ D : Dv k X.F, IsDiv X f D ∧ Rep (0 : J X) D) ∧
  ∀ (x : J X) (S : Finset (Place k X.F)), ∃ E : Dv k X.F, Rep x E ∧ ∀ Q ∈ S, E Q = 0
def SemilinearPreservesPlaceOrders : Prop := ∀ (τ : k ≃+* k) (σ : RingAut X.F), Semi (X := X) (Y := X) τ σ →
  ∃ π : Equiv.Perm (Place k X.F), (∀ Q Q' : Place k X.F, Tr σ Q Q' ↔ Q' = π Q) ∧
    (∀ (Q : Place k X.F) (f : X.F), ord (π Q) (σ f) = ord Q f ∧ (σ f ∈ (π Q).1 ↔ f ∈ Q.1) ∧
      (∀ c : k, Val (π Q) (σ f) (τ c) ↔ Val Q f c) ∧ (IsUnif (π Q) (σ f) ↔ IsUnif Q f) ∧
      ∀ (u : X.F) (A : k⟦X⟧), Tay Q u f A → Tay (π Q) (σ u) (σ f) (PowerSeries.map (τ : k →+* k) A)) ∧
    (∀ (f : X.F) (D : Dv k X.F), IsDiv X f D → IsDiv X (σ f) (Finsupp.mapDomain π D)) ∧
    ∀ ψ : J X →+ J X, IsPull (X := X) (Z := X) (σ : X.F ≃+* X.F).toRingHom ψ →
      ∀ (x : J X) (E : Dv k X.F), Rep x E → Rep (ψ x) (Finsupp.mapDomain π E)
end Any

section Zero
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (X : Cv k)
def ExtensionStatement : Prop := ∀ (k₀ : Type) [Field k₀] [IsAlgClosed k₀] [CharZero k₀] [Algebra k₀ k] (X₀ : Cv k₀)
    (ι : X₀.F →+* X.F), IsConstExt k₀ k ι → (∀ f : X₀.F, dx k X.F (ι f) = ι (dx k₀ X₀.F f)) ∧
  ∀ (τ₀ : k₀ ≃+* k₀) (σ₀ : RingAut X₀.F) (τ : k ≃+* k), Semi (X := X₀) (Y := X₀) τ₀ σ₀ →
    (∀ c : k₀, τ (algebraMap k₀ k c) = algebraMap k₀ k (τ₀ c)) →
    ∃! σ : RingAut X.F, Semi (X := X) (Y := X) τ σ ∧ ∀ f : X₀.F, σ (ι f) = ι (σ₀ f)
end Zero

end
end AbsoluteGrothendieck.GoodReductionLogForms
