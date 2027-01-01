import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Statements.GaloisDeformations.CrystallineLiftingRings
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.UniversalTwists
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CompletedLocalRing
import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Defs
import ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Defs
import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.Defs
import ArtinConjecture.SolubleLayers.ZetaCocycles.StatementFlipped
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import ArtinConjecture.SolubleLayers.Lagrangians.Statement
noncomputable section
namespace ArtinSoluble.Main
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum ReflectionTowerDatum)
open ArtinGalois.Fam (Coef Datum Lies)
open DworkFamily.St (Gal Ql)

structure Data (B : ArtinGalois.Fam.Base) where
  d1 : I1
  d2 : I2 d1
  d3 : I3 B.p d1 d2
  d4 : I4 d3
  d5 : I5 d4
  d6 : I6 d5
  d7 : I7 d6
  d8 : I8 d7
  d9 : I9 d8
  d10 : AuxiliaryFieldDatum d9
  d11 : ReflectionTowerDatum d10
  base : ArtinGalois.Fam.BaseOf B d4
  toC : ∀ x, Qb.toC x = B.iC (B.jp x)

variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B}

variable (Δ c) in
structure Data.Large : Prop where
  ψ : ∀ (D : Datum B) (A : ArtinGalois.Fam.F0 D), ArtinGalois.Fam.DatumOf Δ.d11 D → ArtinGalois.Fam.ArisesFromData D Δ.d8 A → A.ValIn c
  K : ∀ τ : Qb →+* Ql B.p, ∀ x ∈ Δ.d9.K, τ x ∈ c.Ep

def Cond := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5) (d7 : I7 d6),
  I8 d7 → Prop

end ArtinSoluble.Main
