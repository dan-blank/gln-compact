import ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinAllFields.EF.MC.Tr
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] {A G H : Type} [CommRing A] [PComplete p A] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {N : Subgroup G} {θ : Iwasawa A G}

def incl (N : Subgroup G) : N →ₜ* G := ⟨N.subtype, continuous_subtype_val⟩

theorem coeff_push (φ : G →ₜ* H) (U : OpenSubgroup G) (V : OpenSubgroup H) (h : ∀ g ∈ U, φ g ∈ V) (θ : Iwasawa A G) :
    (proj V (push A φ θ)).coeff = (proj U θ).coeff.mapDomain (QuotientGroup.map U.toSubgroup V.toSubgroup φ.toMonoidHom h) := by
  rw [proj_push φ U V h]; rfl

theorem push_congr {s : Set G} (h : Supp s θ) {φ ψ : G →ₜ* H} (e : ∀ g ∈ s, φ g = ψ g) : push A φ θ = push A ψ θ := by
  refine Iwasawa.ext fun V => MonoidAlgebra.coeff_injective ?_
  let U := V.comap φ.toMonoidHom φ.continuous ⊓ V.comap ψ.toMonoidHom ψ.continuous
  rw [coeff_push φ U V fun _ m => m.1, coeff_push ψ U V fun _ m => m.2]
  refine Finsupp.mapDomain_congr fun q m => ?_
  obtain ⟨g, k, rfl⟩ := h _ q (Finsupp.mem_support_iff.1 m)
  exact congrArg QuotientGroup.mk (e g k)

end ArtinAllFields.EF.MC.Tr
