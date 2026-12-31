import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CyclotomicCharacter.Steps
import AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.CommonExtension

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open PadicSections.G.ArtinSchreierPicard (Ac OnK PicardTorsionBasis Cor)
theorem aut_apply_eq_of_mem_closure_of_autLiesOver {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {k : FinitePadicSubfield l} {t x : F} {s : ConstantPreservingAut₃ Ω F} {σ : Au l}
    (hx : x ∈ Subfield.closure (insert t (algebraMap Ω F '' {c | b.j c ∈ k.1}))) (o : AutLiesOver b s σ) (g : IsIsometryFixingField k σ) (e : s.σ t = t) : s.σ x = x := by
  obtain ⟨f, a, c⟩ := o
  refine RingHom.eqOn_field_closure (f := s.σ.toRingHom) (g := RingHom.id F) ?_ hx
  rintro y (rfl | ⟨z, m, rfl⟩)
  · exact e
  · exact (a z).trans (congrArg _ (b.j.injective ((c z).trans (g.2 _ m))))
end ProPGrothendieck.AbsoluteGenusZero.N
