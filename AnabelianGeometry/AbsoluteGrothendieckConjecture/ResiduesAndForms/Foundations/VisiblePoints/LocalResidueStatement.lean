import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

def sameVanishingIdeal (k : Type) [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {n : ℕ}
    (a b : Fin n → Ω) : Prop :=
  ∀ P : MvPolynomial (Fin n) k, eval₂ (algebraMap k Ω) a P = 0 ↔ eval₂ (algebraMap k Ω) b P = 0

def presentsGeometricComponent (k : Type) [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {n : ℕ} (v : Fin n → Ω) (b : Fin n) (G : Type) [Field G] [Algebra k G]
    [Algebra (RatFunc k) G] (ι : G →ₐ[k] Ω) : Prop :=
  Set.range ι = (IntermediateField.adjoin k (Set.range v) : Set Ω) ∧
    ι (algebraMap (RatFunc k) G RatFunc.X) = v b

def placeLiesOver {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] {n : ℕ} (v : Fin n → Ω) (G : Type) [Field G] [Algebra k G] [Algebra (RatFunc k) G]
    [FiniteDimensional (RatFunc k) G] [IsScalarTower k (RatFunc k) G] (ι : G →ₐ[k] Ω)
    (q : Fin n → k) (a : Fin n) (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place k G) : Prop :=
  ∀ j (t : G), ι t = v j / v a →
    t ∈ V.1 ∧ V.1.valuation (t - algebraMap k G (q j / q a)) < 1

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
