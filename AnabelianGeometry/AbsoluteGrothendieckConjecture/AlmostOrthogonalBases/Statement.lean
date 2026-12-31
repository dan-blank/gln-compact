import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Statements.Invariants
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LatticeLemma.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.ActionOnGroupAlgebra
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.SingleRepresentationInvariance.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.VanishingClauses

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal MvPowerSeries

noncomputable section

section C3Defs

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

def realizesInCoordinates (D : AbsoluteGrothendieck.SenModuleBundle.Stmt.senModuleData S L Y) (C C' : Matrix (Fin D.R) (Fin D.R) S.PS)
    (N : leafBundle S L Y) (eqv : Fin N.B.n ≃ Fin (D.R + D.R)) : Prop :=
  N.H = D.H ∧ N.B.m = D.R ∧
    (∀ r ∈ admissibleNormRadii Cp p, N.B.e r = (AbsoluteGrothendieck.SenModuleBundle.Stmt.senBlockIdempotent Y.sF D.T C).submatrix eqv eqv) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∀ w ∈ idempotentBundleSections (N.B.e r) r,
      N.B.na w = AbsoluteGrothendieck.SenModuleBundle.Stmt.senBlockConnection (⇑Y.ds) Y.sF D.T C C' (w ∘ eqv.symm) ∘ eqv) ∧
    (∀ r ∈ admissibleNormRadii Cp p, ∀ σ : N.H, ∀ w ∈ idempotentBundleSections (N.B.e r) r,
      N.B.ρ σ w = AbsoluteGrothendieck.SenModuleBundle.Stmt.senBlockSemilinearAction (Y.act σ)
        (AbsoluteGrothendieck.SenModuleBundle.Stmt.senBlockCocycleMatrix (⇑Y.ds) (MvPowerSeries.C (AbsoluteGrothendieck.SenModuleBundle.Stmt.chiInvScalar S σ)) (D.U σ))
        (w ∘ eqv.symm) ∘ eqv)

def firstCoordinates {n R : ℕ} (eqv : Fin n ≃ Fin (R + R)) (v : Fin n → S.Ainf) : Fin R → S.Ainf :=
  fun i => v (eqv.symm (Fin.castAdd R i))

end C3Defs

def senProjectorBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp] [IsUltrametricDist Cp]
    [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp] (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MulSemiringAction G Cp] (S : W4Base p Cp G), W4Norm S →
    ∀ (L : LeafData S) (Y : leafFunctionData S L) (D : AbsoluteGrothendieck.SenModuleBundle.Stmt.senModuleData S L Y)
      (C C' : Matrix (Fin D.R) (Fin D.R) S.PS) (N : leafBundle S L Y)
      (eqv : Fin N.B.n ≃ Fin (D.R + D.R)), realizesInCoordinates D C C' N eqv →
    ∀ (XX : Finset Cp) (E : Cp → ℝ → Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp))
      (mx : Cp → ℕ), AbsoluteGrothendieck.SenOperatorRankOne.Stmt.leafClassDecomposition N XX E mx → ∀ C0 : ℝ, LeafDerivationBound S L Y C0 →
    ∃ Cb : ℝ, ∃ n1 : ℕ, ∀ n, n1 ≤ n → ∀ x ∈ XX,
      ∀ v ∈ subbundleTowerSections N n (N.B.e (Y.rho n)),
        vectorSpectralNorm S (firstCoordinates eqv (((E x (Y.rho n)).map (Y.jt n)).mulVec v)) ≤
          Cb * vectorSpectralNorm S (firstCoordinates eqv v)

end

end AbsoluteGrothendieck.UniformSenBounds.Core
