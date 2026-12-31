import ArtinConjecture.AllFields.Lifts.LiftingRing.LocalLifts
import ArtinConjecture.AllFields.Lifts.LiftingRing.TorusMap.LocalCharacters
import ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Base F} {S₀ S T : F.Lev} {A R R' k k' : Type} [CommRing A] [CommRing R] [CommRing R'] [Field k] [Field k']
variable {O : Type} [CommRing O] [PComplete p O] {f : 𝒴 n b S →+* R} {x x' : Pt O (T.Tor (n + 1)) R} {z : 𝒴 n b S →+* k}

instance isCNL_liftingRing_quotient_ker [Nontrivial R] : IsCNL (𝒴 n b S ⧸ RingHom.ker f) := 
  have := Ideal.Quotient.nontrivial_iff.2 (RingHom.ker_ne_top f)
  isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
instance pComplete_closure [Nontrivial R] : PComplete p (𝒴 n b S ⧸ RingHom.ker f) := 
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := RingHom.ker f))
  .of_mem (maximalIdeal _) ((isLocLift_universalLift n b S).map (Ideal.Quotient.mk (RingHom.ker f))).2

theorem Under.map (h : Under f x) (g : R →+* R') : Under (g.comp f) (x.map g) := by
  refine ⟨fun v m => have c := (h.1 v m).ch.map g; ⟨c.wild, c.roots⟩, ?_⟩
  let _ := f.toAlgebra
  let _ := (g.comp f).toAlgebra
  have := h.2.map (AlgHom.toLinearMap (⟨g, fun _ => rfl⟩ : R →ₐ[𝒴 n b S] R'))
  rwa [Submodule.map_span, ← Set.range_comp] at this
end ArtinAllFields.GaloisLifts.LiftingRing
