import ArtinConjecture.GaloisFields.Statements.KTypes.FrobeniusReciprocity
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
def tC {K : Type} [Field K] [NumberField K] {n : ℕ} (t : AutomorphicRepresentationsGL.CP K → GL (Fin n) ℂ) : AutomorphicRepresentationsGL.GA K (Fin n) :=
  (MonoidHom.inl _ _) ((MonoidHom.inr _ _) t)
def IsInDiagonalUnitaryTorus {N : ℕ} (t : GL (Fin N) ℂ) : Prop := t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N) ∧ ∀ a b, a ≠ b → t.val a b = 0
def chT {N : ℕ} (k : Fin N → ℤ) (t : GL (Fin N) ℂ) : ℂ := ∏ a, (t.val a a) ^ (k a)
def UnitaryGroupMaschke : Prop := ∀ (n : ℕ) (W Z : Submodule ℂ (GL (Fin n) ℂ → ℂ)), FiniteDimensional ℂ W → (∀ F ∈ W, Continuous F) →
  (∀ t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n), ∀ F ∈ W, (fun g => F (g * t)) ∈ W) → Z ≤ W →
  (∀ t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n), ∀ F ∈ Z, (fun g => F (g * t)) ∈ Z) →
  ∃ C ≤ W, (∀ t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin n), ∀ F ∈ C, (fun g => F (g * t)) ∈ C) ∧ Z ⊓ C = ⊥ ∧ Z ⊔ C = W
def PiInf : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (Pi : AutomorphicRepresentationsGL.Cusp K (Fin N)) (k : AutomorphicRepresentationsGL.CP K → Fin N → ℤ)
  (u : AutomorphicRepresentationsGL.CP K → Fin N → ℂ), Pi.Unitary → (∀ w, Pi.parC w = Finset.univ.val.map (fun a => (k w a, u w a))) →
  (∀ w a, (u w a).re = 0) →
  ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module ℂ Y) (E : (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) →ₗ[ℂ] Y),
    ∀ M : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ), FiniteDimensional ℂ M → (∀ F ∈ M, F ∈ Pi.fin) →
      (∀ t : AutomorphicRepresentationsGL.CP K → GL (Fin N) ℂ, (∀ w, t w ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) → ∀ F ∈ M, SymplecticTransfer.rt (tC t) F ∈ M) →
      (∀ F ∈ M, ∀ t : AutomorphicRepresentationsGL.CP K → GL (Fin N) ℂ, (∀ w, IsInDiagonalUnitaryTorus (t w)) →
        E (SymplecticTransfer.rt (tC t) F) = (∏ w, chT (k w) (t w)) • E F) ∧ (M ≠ ⊥ → ∃ F ∈ M, E F ≠ 0)
end ArtinGalois.HarmonicFormComparison
