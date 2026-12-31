import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.LeafBundle
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafTheorem.LatticeCase

namespace AbsoluteGrothendieck.SenOperatorRankOne.Stmt

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def leafClassDecomposition (N : leafBundle S L Y) (XX : Finset Cp)
    (E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp)) (mx : Cp → ℕ) : Prop :=
  (∀ x ∈ XX, ∀ y ∈ XX, x ≠ y → x - y ∉ leafClassLattice S) ∧
  (∀ x ∈ XX, 0 < mx x) ∧ ∑ x ∈ XX, mx x = N.B.m ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∀ x ∈ XX,
      (∀ i j, E x r i j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ E x r * E x r = E x r ∧
      N.B.e r * E x r = E x r ∧ E x r * N.B.e r = E x r ∧
      (∀ y ∈ XX, y ≠ x → E x r * E y r = 0) ∧
      (E x r).trace = (mx x : MvPowerSeries (Fin S.g) Cp) ∧
      (∀ w ∈ subbundleSections N (E x r) r, N.B.na w ∈ subbundleSections N (E x r) r)) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∀ r' ∈ admissibleNormRadii Cp p, r' ≤ r → ∀ x ∈ XX,
      E x r * E x r' = E x r' ∧ E x r' * E x r = E x r) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∑ x ∈ XX, E x r = N.B.e r) ∧
    (∀ x ∈ XX, ∀ y : Cp, y - x ∈ leafClassLattice S → ∀ r ∈ admissibleNormRadii Cp p,
      ∃ k : ℕ, ∃ ws : Fin k → Fin N.B.n → MvPowerSeries (Fin S.g) Cp,
        (∀ j, ws j ∈ subbundleSections N (E x r) r ∧
          N.B.na (ws j) = (MvPowerSeries.C y : MvPowerSeries (Fin S.g) Cp) • ws j) ∧
        ∀ w ∈ subbundleSections N (E x r) r, ∃ f : Fin k → MvPowerSeries (Fin S.g) Cp,
          (∀ j, f j ∈ tateAlgebraEqualRadius Cp S.g r) ∧ w = ∑ j, f j • ws j) ∧
    (∀ σ : N.H, ∀ x ∈ XX, ∃ x' ∈ XX, chiTwistedAction S σ x - x' ∈ leafClassLattice S ∧
      ∀ r ∈ admissibleNormRadii Cp p, ∀ w ∈ subbundleSections N (E x r) r,
        N.B.ρ σ w ∈ subbundleSections N (E x' r) r) ∧
    leafDecompositionConnectionProperty N XX E

def leafDecompositionIffExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (L : LeafData S) (Y : leafFunctionData S L)
    (N : leafBundle S L Y),
    leafBundleDecomposes N ↔ ∃ XX E mx, leafClassDecomposition N XX E mx

end

end AbsoluteGrothendieck.SenOperatorRankOne.Stmt
