import ArtinConjecture.GaloisFields.Statements.MainTheorems.StrongArtinDedekind
import Functoriality.SmallRank.Assembly.CuspForms.Main
import Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RationalsInducible

theorem inertiaDeg_of_surjective {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (hs : Function.Surjective (algebraMap R S)) (p : Ideal R) (q : Ideal S) [q.LiesOver p] [p.IsMaximal]
    [q.IsMaximal] : q.inertiaDeg R = 1 := by
  rw [Ideal.inertiaDeg_eq_of_isMaximal p q]
  let : Field (R ⧸ p) := Ideal.Quotient.field p
  have hb : Function.Bijective (Algebra.ofId (R ⧸ p) (S ⧸ q)) := by
    refine ⟨(algebraMap (R ⧸ p) (S ⧸ q)).injective, fun y => ?_⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨Ideal.Quotient.mk p x, rfl⟩
  rw [← (AlgEquiv.ofBijective _ hb).toLinearEquiv.finrank_eq, Module.finrank_self]

end ArtinGaloisProofs.RationalsInducible
