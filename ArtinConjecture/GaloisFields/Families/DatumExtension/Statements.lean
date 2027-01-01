import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation
import ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
set_option autoImplicit false
open ArtinGalois.Fam (Base Datum F0 Lies PlaceLiesAbove EOv NatHyperfilter₂)
open DworkFamily.St (DecompositionGroupAt Gal Zb IsFrob)
open LocalCorrespondence (lf)
noncomputable section
namespace ArtinGaloisProofs.rks_one

def Places : Prop := ∀ (B : Base) (F F' : DworkFamily.St.Fld) [NumberField F] [NumberField F'] [NumberField.IsTotallyReal F]
  [NumberField.IsTotallyReal F'] (h : F ≤ F') (v : RamanujanSelberg.Pl F), (∀ P : Ideal Zb, Lies P v → DecompositionGroupAt P ⊓ Gal F ≤ Gal F') →
  Nat.card {v' : RamanujanSelberg.Pl F' // PlaceLiesAbove v' v} * Module.finrank ℚ F = Module.finrank ℚ F' ∧
  ∀ v' : RamanujanSelberg.Pl F', PlaceLiesAbove v' v →
    Ideal.absNorm v'.asIdeal = Ideal.absNorm v.asIdeal ∧
    (∀ y' : NumberField.RingOfIntegers F', ∃ y : NumberField.RingOfIntegers F,
      y' - NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom y ∈ v'.asIdeal) ∧
    (∀ vt : RamanujanSelberg.Pl ↥(B.E ⊔ F), PlaceLiesAbove vt v → ∃ vt' : RamanujanSelberg.Pl ↥(B.E ⊔ F'), PlaceLiesAbove vt' v' ∧ PlaceLiesAbove vt' vt) ∧
    ∀ u : v.adicCompletion F, ∃ u' : v'.adicCompletion F', Valued.v u' = Valued.v u ∧
      ∀ e : LocalCorrespondence.Ext (lf v) (lf v'), EOv h e → e.f u = u'

def FrobEx : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] (P : Ideal Zb), P.IsMaximal → ∃ g, IsFrob k P g

end ArtinGaloisProofs.rks_one
