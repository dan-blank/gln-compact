import Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Reciprocity.RegularWeight.AutomorphicForms.Eigensystems.FixedVectors
import Functoriality.SmallRank.AutomorphicForms.UnitaryU22.HeckeSystem
import Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.TransferInvariance
set_option autoImplicit false
open scoped Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL IsLev dbl)
open AutomorphicCohomology (TS principalLevel₂ IsSph ActsAsSphericalHeckeOperator)
open AutomorphicCohomology.DoubleCosetOrbitIsotypic (cmp_loc cmp_loc_ne)
noncomputable section
namespace ArtinGaloisProofs.l1a
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}
theorem gl_ext {g g' : GLa E N} (h : ∀ w, localComponentGL w g = localComponentGL w g') : g = g' :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w =>
    congrArg (fun x : GL (Fin N) (Fv E w) => x.val a b) (h w))
theorem comm_of {w : Pl E} {y : GLa E N} (hy : localComponentGL w y = 1) (h : GL (Fin N) (Fv E w)) : Commute y (localToAdelicGL w h) := by
  refine gl_ext fun u => ?_
  rw [map_mul, map_mul]
  by_cases e : u = w
  · subst e; rw [hy, one_mul, mul_one]
  · rw [cmp_loc_ne e, one_mul, mul_one]
theorem loc_comm {w u : Pl E} (h : u ≠ w) (a : GL (Fin N) (Fv E w)) (b : GL (Fin N) (Fv E u)) :
    Commute (localToAdelicGL w a) (localToAdelicGL u b) := comm_of (cmp_loc_ne h a) b
theorem mem_prod {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} {g : GLa E N} :
    g ∈ prodGL J ↔ ∀ w, localComponentGL w g ∈ J w := by
  simp [prodGL, Subgroup.mem_iInf]
theorem loc_mem {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} {w : Pl E} {x : GL (Fin N) (Fv E w)} (h : x ∈ J w) :
    localToAdelicGL w x ∈ prodGL J := mem_prod.2 fun u => by
  by_cases e : u = w
  · subst e; rwa [cmp_loc]
  · rw [cmp_loc_ne e]; exact one_mem _
theorem fac {J : ∀ w : Pl E, Subgroup (GL (Fin N) (Fv E w))} (w : Pl E) : ∀ x ∈ prodGL J, ∃ k, localToAdelicGL w k ∈ prodGL J ∧
    ∀ h, Commute (x * (localToAdelicGL w k)⁻¹) (localToAdelicGL w h) := fun x hx =>
  ⟨localComponentGL w x, loc_mem (mem_prod.1 hx w), fun h => comm_of (by rw [map_mul, map_inv, cmp_loc, mul_inv_cancel]) h⟩
end ArtinGaloisProofs.l1a
