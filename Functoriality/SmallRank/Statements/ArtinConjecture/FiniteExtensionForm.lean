import Mathlib
import Functoriality.SmallRank.Statements.MaassForms.Classical
open NumberField IsDedekindDomain Filter Topology
open scoped Pointwise
noncomputable section
namespace ArtinStatementVariant

section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {n : ℕ}
  (ρ : Representation ℂ Gal(L/F) (Fin n → ℂ))

instance instSMulCommClassAlgEquivRingOfIntegers : SMulCommClass Gal(L/F) (𝓞 F) (𝓞 L) where
  smul_comm σ r x := by
    apply RingOfIntegers.ext
    change σ (((r • x : 𝓞 L)) : L) = ((r • (σ • x) : 𝓞 L) : L)
    rw [Algebra.smul_def, Algebra.smul_def]
    change σ (algebraMap F L r * (x : L)) = algebraMap F L r * σ (x : L)
    rw [map_mul, AlgEquiv.commutes]

end

end ArtinStatementVariant
