import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.CohomologicalHeckeSystems
open ArtinGalois.Fam
variable {B : Base} (D : Datum B) {M : Type} [AddCommGroup M] [Module ℂ M]
def comp (g : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K) := fun a b => (g.val a b) w
def IsProd (U : Subgroup (FiniteAdelicGL₁₁ D)) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) : Prop :=
  (∀ g : FiniteAdelicGL₁₁ D, g ∈ U ↔ ∀ w, ∃ h ∈ Uw w, h.val = comp D g w) ∧ ∀ᶠ w in cofinite, Uw w = RamanujanSelberg.KO w D.N
def ev (w : RamanujanSelberg.Pl D.K) (j : ℕ) (a : Multiset ℂ) : ℂ := (Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (j * (D.N - j)) * a.esymm j
end ArtinGalois.CohomologicalHeckeSystems

namespace ArtinGalois.CohomologicalHeckeSystems
open ArtinGalois.Fam ArtinGalois.Aut
variable {B : Base} (D : Datum B)
def Fix {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (Uw : Subgroup (GL (Fin n) x.K)) : Submodule ℂ σ.V :=
  ⨅ g ∈ Uw, LinearMap.ker (σ.π g - 1)
end ArtinGalois.CohomologicalHeckeSystems
