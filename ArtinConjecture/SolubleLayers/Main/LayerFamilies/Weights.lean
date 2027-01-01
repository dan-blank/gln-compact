import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.SolubleLayers.Main.Defs
import ArtinConjecture.SolubleLayers.BoundaryPoints.Setting
import ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
import ArtinConjecture.GaloisFields.Statements.MainTheorems.SmoothInfinitesimalParameter
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf SrW Off IsCuspidalBaseChange₃ PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {Bz : Z.Base B.p} {K K' : LimitField B.p}
  
open ArtinGalois.Data (stepWeights)

structure Arch : Prop where
  inf : ArtinGalois.TopN2.InfPar'
  span : ∀ (k : DworkFamily.St.Fld) [NumberField k] (n) (φ : RamanujanSelberg.G k n → ℂ), 0 < n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 →
    RamanujanSelberg.IsCuspForm ψ ∧ ∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u ψ a

end ArtinSoluble.Main.LayerFamilies
