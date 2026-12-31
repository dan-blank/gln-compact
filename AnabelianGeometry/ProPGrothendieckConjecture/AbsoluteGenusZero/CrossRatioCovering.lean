import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P} {a b c d a' b' : Cusp₂ S} {κ α : CuspidalAut S} {e : Cusp₂ S → ℤ_[p]} {ψ : P → ℤ_[p]}
variable (S) in
def AllLayersGenusZero : Prop := ∀ O, IsLayer₂ S O → IsGenusZeroSubgroup S O ∧ LayerProperties S O ∧ (∀ (a b : Cusp₂ S) n, ¬ SameCuspClass O a b → ∀ y ∈ sb O a b n, ps O a b y = p ^ n * ps (sb O a b n) a b y) ∧ ∀ κ : CuspidalAut S, IsLayer₂ S (CuspidalAut.mp κ O) ∧
  ∀ a b, (SameCuspClass (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) ↔ SameCuspClass O a b) ∧ (∀ y ∈ O, ps (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) (κ.1.1 y) = κ.1.2.1 * ps O a b y) ∧ ∀ n, CuspidalAut.mp κ (sb O a b n) = sb (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) n
variable (H : AllLayersGenusZero S) (l : IsLayer₂ S O) {k : Type} [Field k] {u : Subgroup P → Cusp₂ S → k} {ζ : ℕ → k}
include H
include l
end ProPGrothendieck.AbsoluteGenusZero
