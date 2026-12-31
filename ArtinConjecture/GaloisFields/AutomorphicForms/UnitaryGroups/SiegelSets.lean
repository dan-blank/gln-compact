import Functoriality.SmallRank.AutomorphicForms.CuspidalDensity.Statement
import ArtinConjecture.GaloisFields.Statements.UnitaryGroups.AdelicPoints
import ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.LatticeAndPointsDefs
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.QuasiSplitUnitaryReduction
open NumberField Matrix MeasureTheory Filter IsDedekindDomain ArtinGalois.UGrp
open scoped QuadraticAlgebra

variable {Kp : Type} [Field Kp] [NumberField Kp] (d : Kp) {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev AKd : Type := Q (A Kp) (algebraMap Kp (A Kp) d)
def φd : Q Kp d →+* AKd d := quadraticRingMap (algebraMap Kp (A Kp)) d

section red
variable {N : ℕ} (D : Datum Kp (Fin N))

abbrev adelicUnitaryTopology : TopologicalSpace (UnitaryAdelicPoints₂ D) := TopologicalSpace.induced
  (fun g : UnitaryAdelicPoints₂ D => (fun i j => (((g : GL (Fin N) (AKd D.d)) : Matrix (Fin N) (Fin N) (AKd D.d)) i j).re, fun i j => (((g : GL (Fin N) (AKd D.d)) : Matrix (Fin N) (Fin N) (AKd D.d)) i j).im,
    fun i j => ((((g⁻¹ : UnitaryAdelicPoints₂ D) : GL (Fin N) (AKd D.d)) : Matrix (Fin N) (Fin N) (AKd D.d)) i j).re,
    fun i j => ((((g⁻¹ : UnitaryAdelicPoints₂ D) : GL (Fin N) (AKd D.d)) : Matrix (Fin N) (Fin N) (AKd D.d)) i j).im)) inferInstance
abbrev borelAdelicGroup : MeasurableSpace (UnitaryAdelicPoints₂ D) := @borel _ (adelicUnitaryTopology D)
attribute [local instance] adelicUnitaryTopology borelAdelicGroup

structure QuasiSplitBorel where
  n : ℕ
  τ : Fin N → Fin N
  wt : Fin N → ℤ
  hS : ∀ i j, D.H i j = if j = τ i then 1 else 0
  inj : Function.Injective wt
  neg : ∀ i, wt (τ i) = -wt i
  bd : ∀ i, |wt i| ≤ n
  rng : ∀ z : ℤ, z ≠ 0 → |z| ≤ n → ∃ i, wt i = z

def ΓU : Subgroup (UnitaryAdelicPoints₂ D) := (rat D).range
def mat (g : UnitaryAdelicPoints₂ D) : Matrix (Fin N) (Fin N) (AKd D.d) := ((g : GL (Fin N) (AKd D.d)) : Matrix (Fin N) (Fin N) (AKd D.d))
variable {D}
end red
end ArtinGalois.QuasiSplitUnitaryReduction
