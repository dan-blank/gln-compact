import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.N
open Filter ProPGrothendieck.CurveTowers.U.V
structure LimitField₂ (p : ℕ) {Ω : Type} [Field Ω] (v : AbsoluteValue Ω ℝ) where
  K : Type
  [k1 : NontriviallyNormedField K] [k2 : IsUltrametricDist K] [k3 : CompleteSpace K] [k4 : IsAlgClosed K] [k5 : CharP K p]
  F : Ultrafilter ℕ
  A : Subring (ℕ → Ω)
  r : A →+* K
  le : ↑F ≤ (atTop : Filter ℕ)
  mem : ∀ a, a ∈ A ↔ ∃ C, ∀ᶠ n in F, v (a n) ^ p ^ n ≤ C
  nrm : ∀ a : A, Tendsto (fun n => v (a.1 n) ^ p ^ n) F (nhds ‖r a‖)
  sur : Function.Surjective r
attribute [instance] LimitField₂.k1 LimitField₂.k2 LimitField₂.k3 LimitField₂.k4 LimitField₂.k5
end ProPGrothendieck.CurveTowers.U.N
