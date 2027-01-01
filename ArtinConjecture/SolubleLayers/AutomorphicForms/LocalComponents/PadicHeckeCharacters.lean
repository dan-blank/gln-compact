import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.SolubleLayers.Main.Defs
import ArtinConjecture.SolubleLayers.BoundaryPoints.Setting
import ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
import ArtinConjecture.SolubleLayers.ZetaCocycles.RootPowers
import ArtinConjecture.SolubleLayers.Main.LayerFamilies.Weights
import ArtinConjecture.SolubleLayers.Main.BoundaryData.InitialFormSlopes
import ArtinConjecture.SolubleLayers.ZetaCocycles.PadicCharacterWeight
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaussSum
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.X.D9.InducedApproximants
open Filter hiding mem_sup
open Polynomial NumberField Topology Main
open Main.LayerFamilies (mem_sup step_neg)
open ArtinGalois.Fam (Datum F0 SatAt)
open ArtinGalois.Data (stepWeights)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {D : Datum B} {A : F0 D} {Bz : Z.Base B.p}

instance numberField (A : F0 D) : NumberField ↥(D.K ⊔ A.M) := by
  have := A.finiteDimensional_Mt
  have o : IsOpen (Gal (D.K ⊔ A.M) : Set GQ) := Subgroup.isOpen_mono (H₁ := Gal D.K ⊓ Gal A.Mt)
    (fun g h => mem_sup.2 ⟨h.1, (A.hM g).2 (((A.hMt g).1 h.2).imp_right (·.1))⟩) ((FrobeniusInertiaGalois₂.isOpen_Gal _).inter (FrobeniusInertiaGalois₂.isOpen_Gal _))
  exact { to_finiteDimensional := (InfiniteGalois.isOpen_iff_finite _).1 o }

variable (A)
variable {A} (η : A.Wax →* (Qp B.p)ˣ)

variable {η} {n : ℕ} (hη : ∀ g, η g ^ B.p ^ n = 1)
include hη

end ArtinSoluble.X.D9.InducedApproximants
