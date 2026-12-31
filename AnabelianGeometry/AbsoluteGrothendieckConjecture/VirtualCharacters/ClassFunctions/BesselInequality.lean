import Mathlib

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.X
open AbsoluteGrothendieck.VirtualCharacterLemmas
open scoped ComplexConjugate

noncomputable def emb {G : Type} [Fintype G] (f : G → ℂ) : EuclideanSpace ℂ G :=
  WithLp.toLp 2 fun g => ((Real.sqrt (Fintype.card G : ℝ)⁻¹ : ℝ) : ℂ) * f g

variable {G : Type} [Group G]

end AbsoluteGrothendieck.VirtualCharacterLemmas.X
