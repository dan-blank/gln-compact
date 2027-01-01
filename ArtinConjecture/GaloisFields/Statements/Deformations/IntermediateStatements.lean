import ArtinConjecture.GaloisFields.Statements.Automorphy.RamificationBreaks
import ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.IntegralForms
import ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Statement
import Reciprocity.RegularWeight.Statements.EndStatements.ReciprocityFullCompatibility
set_option autoImplicit false
open scoped NumberField Matrix Classical Pointwise
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.Loc ArtinGalois.BMid
noncomputable section
namespace ArtinGalois.AutomorphyLiftingGlobalData
def SatOf {k : Type} [Field k] [NumberField k] {n : ℕ} (w : RamanujanSelberg.Pl k) (φ : RamanujanSelberg.G k n → ℂ) (a : Multiset ℂ) : Prop :=
  ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 ∧ RamanujanSelberg.Sat w ψ a
def FloorFin : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (Tw : ArtinGalois.FieldTowers.Tower2 k) (e : ℕ), (Tw.Floor e).Finite

def N_abs : Prop := CountAlg → ArtinGalois.UnitaryFormCount.AbsCount
end ArtinGalois.AutomorphyLiftingGlobalData
