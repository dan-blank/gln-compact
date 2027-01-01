import ArtinConjecture.AllFields.RigidSpaces.Etale
import ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import ArtinConjecture.AllFieldsProofs.RigidSpaces.KunzHeightFormula.DimensionOne
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CohenCoefficientRings
namespace ArtinAllFields.Stalk
open IsLocalRing ArtinSoluble CA TensorProduct

variable {A B S K : Type} [CommRing A] [CommRing B] [CommRing S] [Field K]

structure Cover [IsLocalRing B] (g : B →+* S) : Prop where
  loc : IsLocalHom g
  flat : g.Flat
  reg : IsRegularLocalRing (S ⧸ (maximalIdeal B).map g)

section
variable [IsLocalRing B] [IsLocalRing S] {g : B →+* S}

theorem Cover.flat_of_comp (h : Cover g) {f : A →+* B} (k : (g.comp f).Flat) : f.Flat := by
  obtain ⟨l, fl, -⟩ := h
  algebraize [f, g, g.comp f]
  have : IsLocalHom (algebraMap B S) := l
  have : Module.FaithfullyFlat B S := .of_flat_of_isLocalHom
  refine Module.Flat.iff_lTensor_injective'.2 fun I => ?_
  refine (Module.FaithfullyFlat.lTensor_injective_iff_injective B S (AlgebraTensorModule.lTensor B B I.subtype)).1 ?_
  have i := (Module.Flat.lTensor_preserves_injective_linearMap (M := S) I.subtype I.injective_subtype).comp
    (AlgebraTensorModule.cancelBaseChange A B B S I).injective
  exact .of_comp (f := AlgebraTensorModule.cancelBaseChange A B B S A)
    (congr(Function.Injective ⇑$(AlgebraTensorModule.lTensor_comp_cancelBaseChange A B B (M := S) I.subtype)).mp i)

variable [IsNoetherianRing B] [IsNoetherianRing S]

theorem Cover.regular_iff (h : Cover g) : IsRegularLocalRing S ↔ IsRegularLocalRing B := by
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra B S, algebraMap B S = g := ⟨g.toAlgebra, rfl⟩
  obtain ⟨_, fl, _⟩ := h
  have := RingHom.flat_algebraMap_iff.1 fl
  exact ⟨fun _ => RegularLocalRings.of_flat B S, fun _ => RegularLocalRings.of_fibre B S⟩

theorem Cover.isCohenMacaulay_iff_of_cover (h : Cover g) : IsCM S ↔ IsCM B := by
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra B S, algebraMap B S = g := ⟨g.toAlgebra, rfl⟩
  obtain ⟨_, fl, _⟩ := h
  have := RingHom.flat_algebraMap_iff.1 fl
  exact (IsCM.iff_flat B S).trans (and_iff_left (RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ _))

end

variable (p : ℕ) [CharP K p] [IsLocalRing S] [Algebra S K] (su : Function.Surjective (algebraMap S K)) {ι : Type} {y : ι → S}
  (hy : ∀ i, algebraMap S K (y i) = 0)
include su hy

end ArtinAllFields.Stalk
