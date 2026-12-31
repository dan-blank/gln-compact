import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part13

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open ProPGrothendieck.CurveTowers.S
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {W : ValuationSubring X.E} {a t : X.E}
structure lhD (t : X.E) {r : ℕ} (S : Fin (r + 1) → ValuationSubring X.E) (Z : X.E) (V : OpenSubgroup X.F) (γ : X.F) (ζ f₀ f₂ : X.E) (W : ValuationSubring X.E) (G : Fin (r + 1) → X.E) (g : Fin r → X.E) (M o j : ℕ) : Prop where
  k : lhK X t
  ds : PlacesInDistinctOrbits X ⊤ S
  z1 : Z ∈ Lo X V ![S 0] ⊤ t
  z2 : Z ∉ S 0
  z3 : X.IsFixedBySubgroup₆ ⊤ (Z ^ p - Z)
  ze : HasTwoPoles X V t (S 0) (γ • S 0) ζ
  ix : 6 < V.toSubgroup.index
  gz : γ • Z ≠ Z
  lb : ∀ U U' σ (u : PlaceCondition X ⊤ ![S 0] U) (u' : PlaceCondition X ⊤ ![S 0] U'), (∀ δ : X.F, δ • ζ ∈ valueAgreementSubring u.1 u'.1 σ) → ∃ β, IsLevelMapOver X V σ β ∧ β ζ = ζ ∧ carriesPlaceOnLevel V β U U' ∧ (∀ a ∈ levelSubfield X V, ∀ δ : X.F, β (δ • a) = δ • β a) ∧ carriesPlaceOnLevel V β (S 0) (S 0) ∧ carriesPlaceOnLevel ⊤ β W W
  G0 : G 0 = 1
  G1 : ∀ i : Fin r, HasTwoPoles X ⊤ t (S i.succ) (S 0) (G i.succ)
  g1 : ∀ i, HasTwoPoles X V t (S i.succ) (S 0) (g i)
  w : IsPlaceTrivialOnConstants X.k W
  d2 : HasDivisor₂ X ⊤ ![W, S 0] ![p ^ j, -p ^ j] f₂
  n2 : hasValueAt₂ (S 0) (f₂ / Z ^ p ^ j) (1 : X.k)
  d0 : HasDivisor₂ X ⊤ (Fin.cons W fun i => S i.succ : Fin (r + 1) → _) (M • (Fin.cons r fun _ => -1 : Fin (r + 1) → ℤ)) f₀
  n0 : hasValueAt₂ (S 0) (f₀ / 1) (1 : X.k)
  no : ∀ i : Fin r, hasValueAt₂ (S i.succ) ((f₀ / G i.succ ^ M) ^ o) (1 : X.k)
end ProPGrothendieck.CurveTowers.A.H
