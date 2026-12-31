import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.CyclicSubgroups
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Statements.InnerElements
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Unit

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField Polynomial
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
theorem exists_algEquiv_map_transcendental_eq [IsAlgClosed Ω] (d : Algebra.trdeg K Ω = 1) {t u : Ω} (ht : Transcendental K t) (hu : Transcendental K u) : ∃ θ : Ω ≃ₐ[K] Ω, θ t = u := by
  have A : ∀ {t : Ω}, Transcendental K t → IsAlgClosure (Algebra.adjoin K {t}) Ω := fun {t} ht => by
    have i : AlgebraicIndependent K ![t] := algebraicIndependent_unique_type_iff.2 ht
    have b := (i.isTranscendenceBasis_of_trdeg_le_of_finite (by simp [d])).isAlgebraic
    rw [show Set.range ![t] = {t} by simp] at b
    exact ⟨inferInstance, b⟩
  have := A ht
  have := A hu
  let e := algEquivOfTranscendental K t ht
  let f := algEquivOfTranscendental K u hu
  let g := IsAlgClosure.equivOfEquiv Ω Ω (e.symm.toRingEquiv.trans f.toRingEquiv)
  have h : ∀ q, g (aeval t q) = aeval u q := fun q => by
    rw [show aeval t q = algebraMap _ Ω (e q) by simp [e], show aeval u q = algebraMap _ Ω (f q) by simp [f], IsAlgClosure.equivOfEquiv_algebraMap]; simp
  exact ⟨{ g with commutes' := fun a => by simpa using h (C a) }, by simpa using h X⟩
variable {t : Ω} [Algebra.IsAlgebraic K⟮t⟯ Ω] {D : Set (ValuationSubring K⟮t⟯)} (tp : IsThreePointSet t D)
include tp
end ProPGrothendieck.HyperbolicCurves
