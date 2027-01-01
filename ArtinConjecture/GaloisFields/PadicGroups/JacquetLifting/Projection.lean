import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
import ArtinConjecture.GaloisFields.PadicGroups.JacquetLifting.TwistedAverage
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.HeckeSums
set_option autoImplicit false
open Matrix SymplecticTransfer Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f41
variable {x : LocalCorrespondence.LF} {n i c : ℕ} {σ : LocalCorrespondence.Irr x n} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ}

theorem exists_fix (a : σ.V) : ∃ M, ∀ M', M ≤ M' → FixesVector σ.π (PrincipalCongruenceSubgroupGL x.v (Fin n) M') a := by
  obtain ⟨M, hM⟩ := exists_principalCongruenceSubgroupGL (v := x.v) (U := {g : GL (Fin n) x.K | σ.π g a = a})
    ((σ.smooth a).mem_nhds (by simp))
  exact ⟨M, fun M' h g hg => hM g (principalCongruenceSubgroupGL_anti h hg)⟩
end ArtinGaloisProofs.f41
