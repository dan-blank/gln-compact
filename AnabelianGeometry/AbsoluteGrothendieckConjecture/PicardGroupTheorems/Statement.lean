import AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.PicardStatements

namespace AbsoluteGrothendieck.PicZeroTheorems
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (IsRiemannGenus)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
noncomputable section

def PicZeroDivisibleCharZero : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (X : Cv k) (n : ℕ), 1 ≤ n →
  ∀ x : J X, ∃ y : J X, n • y = x
def PicZeroTorsionCountCharZero₂ : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (X : Cv k) (g n : ℕ), IsRiemannGenus k X.F g →
  (n : k) ≠ 0 → (Tor X n).ncard = n ^ (2 * g)
def PicZeroTorsionCountCharP : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : Cv (Fb p)) (g n : ℕ), IsRiemannGenus (Fb p) X.F g →
  (n : Fb p) ≠ 0 → (Tor X n).ncard = n ^ (2 * g)
end
end AbsoluteGrothendieck.PicZeroTheorems
