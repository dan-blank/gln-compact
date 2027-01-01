import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Domain
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.SolubleLayers.Algebra.Normality.NormalDomains
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CohenStructure
open IsLocalRing
namespace ArtinSoluble.L
open Iwasawa

namespace Edge
variable {p : ℕ} [Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] (E : Edge p G)

variable (A Λ : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ]

variable [IsAdicComplete (maximalIdeal Λ) Λ] [IsAdicComplete (maximalIdeal A) A]

theorem isPrime_map (P : Ideal Λ) [P.IsPrime] : (P.map (algebraMap Λ (E.𝔸 Λ))).IsPrime := by
  obtain ⟨S, _, _, _, _, _, π, _, g, -, hg, e⟩ := exists_image p (Ideal.Quotient.mk P)
  have := hg.isDomain
  rw [← P.mk_ker, e, RingHom.ker_comp_of_injective π hg, ← E.ker_spec]
  exact RingHom.ker_isPrime _

instance faithfulSMul : FaithfulSMul Λ (E.𝔸 Λ) :=
  have : Module.FaithfullyFlat Λ (E.𝔸 Λ) := ⟨fun m h => by
    rw [eq_maximalIdeal h, Ideal.smul_top_eq_map, Ne, Submodule.restrictScalars_eq_top_iff]; exact (E.isPrime_map Λ _).ne_top⟩
  inferInstance

variable [IsDomain Λ] [IsIntegrallyClosed Λ] [CharZero Λ]

end Edge
end ArtinSoluble.L
