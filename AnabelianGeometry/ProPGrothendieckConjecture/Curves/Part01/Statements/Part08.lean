import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter IntermediateField
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
section
variable {p : ℕ} [Fact p.Prime] {K κ Ω Q E : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (PadicAlgCl p) Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group E] [TopologicalSpace E] {M : IntermediateField (PadicAlgCl p) Ω}
  (𝓘 : Set (Set Q)) (ι : κ →+* PadicAlgCl p) (h : Ge M →* Q)
structure LayerWithFilledCusps where
  O : OpenSubgroup Q
  P : Type
  [p1 : Group P] [p2 : TopologicalSpace P] [p3 : IsTopologicalGroup P] [p4 : CompactSpace P] [p5 : TotallyDisconnectedSpace P]
  r : ℕ
  x : Fin (r + 2) → P
  q : O.toSubgroup →* P
  L : IntermediateField (PadicAlgCl p) Ω
  k : Ge L →* P
  fe : IsFreeProPOn₂ p x ∧ (∃ C 𝓙, SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} 𝓙 L C k) ∧ ¬ commutator (Ge L) ≤ MaxProPUnramifiedKernel L ∅ p
  lk : (∀ z, z ∈ L ↔ ∀ u, h u ∈ O → u.1 z = z) ∧ ∀ (u : Ge M) (v : Ge L) m, (∀ z, u.1 z = v.1 z) → q ⟨h u, m⟩ = k v
attribute [instance] LayerWithFilledCusps.p1 LayerWithFilledCusps.p2 LayerWithFilledCusps.p3 LayerWithFilledCusps.p4 LayerWithFilledCusps.p5
variable {h} (l : LayerWithFilledCusps h) (j : Q →* E) (π : E →* (κ ≃ₐ[K] κ))
end
end ProPGrothendieck.CurveTowers.A
