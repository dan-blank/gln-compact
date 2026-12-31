import ForMathlib.Complements

open CategoryTheory Limits Simplicial Module

universe w w' v u v' u'

namespace Science.SolomonTits

def Wedge {ι : Type w} (X : ι → Type w') (x : ∀ i, X i) : Type (max w w') :=
  Quot (fun a b : Unit ⊕ (Σ i, X i) ↦ ∃ i, a = Sum.inl () ∧ b = Sum.inr ⟨i, x i⟩)

instance {ι : Type w} (X : ι → Type w') (x : ∀ i, X i) [∀ i, TopologicalSpace (X i)] :
    TopologicalSpace (Wedge X x) :=
  inferInstanceAs (TopologicalSpace (Quot _))

variable {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]

end Science.SolomonTits
