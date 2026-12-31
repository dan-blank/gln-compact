import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace HR

abbrev Qb : Type := AlgebraicClosure ℚ

abbrev UnitsGroupRing₂ : Type := MonoidAlgebra ℤ Qbˣ

def groupRingPowerMap (j : ℕ) : UnitsGroupRing₂ →+* UnitsGroupRing₂ := MonoidAlgebra.mapDomainRingHom ℤ (powMonoidHom j : Qbˣ →* Qbˣ)

def groupRingSumHom : UnitsGroupRing₂ →+* Qb := (MonoidAlgebra.lift ℤ Qb Qbˣ (Units.coeHom Qb)).toRingHom

def oneAdd (x : Qbˣ) : (PowerSeries UnitsGroupRing₂)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.2 (by simp) :
    IsUnit (1 + PowerSeries.C (MonoidAlgebra.single x (1 : ℤ)) * PowerSeries.X)).unit

def laT (e : UnitsGroupRing₂) : PowerSeries UnitsGroupRing₂ := ((Finsupp.prod e.coeff fun x n => oneAdd x ^ n : (PowerSeries UnitsGroupRing₂)ˣ) : PowerSeries UnitsGroupRing₂)

def groupRingLambdaCoeff (i : ℕ) (e : UnitsGroupRing₂) : UnitsGroupRing₂ := PowerSeries.coeff i (laT e)


def unitResidue₂ (PP : ValuationSubring Qb) (x : Qbˣ) (h : PP.valuation (x : Qb) = 1) :
    (IsLocalRing.ResidueField PP)ˣ :=
  Units.map (IsLocalRing.residue PP).toMonoidHom (PP.unitGroupMulEquiv ⟨x, (PP.mem_unitGroup_iff x).2 h⟩)

open Classical in
def uMap (PP : ValuationSubring Qb) (e : UnitsGroupRing₂) : MonoidAlgebra ℤ (IsLocalRing.ResidueField PP)ˣ :=
  e.coeff.sum fun x n => if h : PP.valuation (x : Qb) = 1 then MonoidAlgebra.single (unitResidue₂ PP x h) n else 0

abbrev PlaceDegreeTuple (K : Type) [Field K] (r : ℕ) : Type := ValuationSubring (HE.Cl K) × ℕ × (Fin r → HE.Cl K)

structure PlaceCalculusFamily (K : Type) [Field K] where
  n : ℕ
  PL : Set (ValuationSubring (HE.Cl K))
  a : ValuationSubring (HE.Cl K) → Fin n → Option (HE.Cl K)
  Gla : ℕ → ℕ → Subgroup (HE.GK K)
  ze : ℕ → ValuationSubring (HE.Cl K) → HE.Cl K
  same : ℕ → ℕ → ℕ → (r : ℕ) → PlaceDegreeTuple K r → PlaceDegreeTuple K r → Prop

variable {K : Type} [Field K]

def Dat (Fm : PlaceCalculusFamily K) (p r m b : ℕ) : Set (PlaceDegreeTuple K r) :=
  {x | x.1 ∈ Fm.PL ∧ (∃ g ∈ Fm.Gla m b, HE.Fr p g x.1 x.2.1) ∧ Function.Injective x.2.2 ∧
    ∀ j, x.2.2 j ^ (p ^ x.2.1) = x.2.2 j ∧ ¬ ∃ i, Fm.a x.1 i = some (x.2.2 j)}

def ab (p l b : ℕ) : ℕ := orderOf ((p : ZMod (l ^ b)))

def IsIntegralOverPadicInt (l : ℕ) [Fact l.Prime] {N : Type} [Field N] [Algebra ℚ_[l] N] (x : N) : Prop :=
  ∃ f : Polynomial ℤ_[l], f.Monic ∧ (f.map ((algebraMap ℚ_[l] N).comp PadicInt.Coe.ringHom)).eval x = 0

def ofUnitsMultiset (A : Multiset Qbˣ) : UnitsGroupRing₂ := (A.map fun a => MonoidAlgebra.single a (1 : ℤ)).sum

end HR
end G
end PadicSections
