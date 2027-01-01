import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.AdelicCoverTopology
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticBasic
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.Basic
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
noncomputable section
namespace EisensteinContinuation.D
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover E4 GlobalWeilRepresentation EisensteinContinuation.C
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {m : SymplecticMeasureData F S0 n}
  {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
variable (S0 n) in
def AdelicMaximalCompactSubgroup : Subgroup (GA F S0 n) where
  carrier := AdelicMaximalCompactSp S0 n
  one_mem' := one_mem_KA
  mul_mem' := mul_mem_KA
  inv_mem' := inv_mem_KA
instance : CompactSpace (AdelicMaximalCompactSubgroup (F := F) S0 n) := isCompact_iff_compactSpace.1 isCompact_adelicMaximalCompact
variable (S0 n) in
def νK : Measure (AdelicMaximalCompactSubgroup (F := F) S0 n) := Measure.haar
instance : (νK (F := F) S0 n).IsHaarMeasure := inferInstanceAs (Measure.haar).IsHaarMeasure
variable (C M) in
def lk (k : AdelicMaximalCompactSubgroup (F := F) S0 n) : AdelicMetaplecticGroup C M := liftH C M k.1
variable [NeZero n]
end EisensteinContinuation.D
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
noncomputable section
namespace EisensteinContinuation.D
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover E4 GlobalWeilRepresentation EisensteinContinuation.C
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}
  {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
variable [NeZero n]
def eH (e h0 : AdelicMetaplecticGroup C M → ℂ) (y : AdelicMetaplecticGroup C M) : ℂ := ∫ k, e (lk C M k) * h0 ((lk C M k)⁻¹ * y) ∂νK S0 n
variable {e h0 : AdelicMetaplecticGroup C M → ℂ} {K : Set (GA F S0 n)}
end EisensteinContinuation.D
end
end
