import ArtinConjecture.AllFields.PadicFamilies.Soluble.Obstruction.AuxiliaryPrimes
import ArtinConjecture.AllFields.Monodromy.FiniteGeneration
noncomputable section
namespace ArtinAllFields.SL.SolubleObstruction
open ArtinSoluble ArtinSoluble.CA Gal Framed IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : ArtinAllFields.Fld E} {n : ℕ} {v : F.Prime} {H H' Z : Type} [Group H] [Group H'] [CommGroup Z] {r s : F.G → H}

theorem exists_cl [TopologicalSpace Z] [IsFiniteZpModule p Z] (f : v.D →ₜ* Z) : ∃ G : v.H →ₜ* Z, ∀ g : v.D, G (cl v.D .univ g) = f g := by
  simp only [cl_coe]
  exact Cl.exists_lift (fun a ha => (not_forall.1 (mt (IsFiniteZpModule.eq_one (p := p)) ha)).imp fun U h => ⟨h, IsFiniteZpModule.exists_pow_mem U⟩) f fun _ h => (h trivial).elim

end ArtinAllFields.SL.SolubleObstruction
