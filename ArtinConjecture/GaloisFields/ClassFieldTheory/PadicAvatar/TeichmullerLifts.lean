import ArtinConjecture.GaloisFields.ClassFieldTheory.PadicAvatar.FiniteIdeleCharacters
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.EllipticCurves.TateModule.Main
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinGaloisProofs.LocalIdeleConjugation
open AutomorphicRepresentationsGL (ev abF)
open ArtinGalois.AutZ
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem apply_sg_one_eq_zero_of_notMem {j : ℂ →+* ℂ_[p]} {e : (K →+* ℂ) → AutomorphicRepresentationsGL.FiniteAdeles₄ K →+* ℂ_[p]} (he : IsPadicAdelicExtension j e) (σ : K →+* ℂ)
    {v : RamanujanSelberg.Pl K} (hv : (p : 𝓞 K) ∉ v.asIdeal) : e σ (sg v 1) = 0 := by
  obtain ⟨l, hl, hlv⟩ := exists_prime_mem v
  refine map_finiteAdeleSingle_one_eq_zero (e σ) (he σ).1 hlv (le_of_eq ?_)
  rw [(he σ).2]
  simp only [map_natCast]
  exact (norm_nat hl (by rintro rfl; exact hv hlv)).symm

end ArtinGaloisProofs.LocalIdeleConjugation
