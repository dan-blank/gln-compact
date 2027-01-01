import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Induction.InducedRepresentation
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.LargerConstantsAction.Main
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.CrossRatios
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.ModelsAndCentres
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Statements

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField Module Filter ProPGrothendieck.AbsoluteGenusZero.N TensorProduct
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem in_nu {p : ℕ} [Fact p.Prime] {K K' Ω : Type} [Field K] [Field K'] [Field Ω] [Algebra K Ω] [Algebra K' Ω] {L : IntermediateField K Ω} {L' : IntermediateField K' Ω}
    (h : ∀ V : ValuationSubring Ω, IsPlaceTrivialOnConstants K' V → IsPlaceTrivialOnConstants K V) (r : Ge L' →* Ge L) (hc : Continuous r) (hr : ∀ s x, (r s).1 x = s.1 x) {l} (m : l ∈ PadicH1OfSubfield p L) : l ∘ r ∈ PadicH1OfSubfield p L' := by
  obtain ⟨q1, q2, q3⟩ := h1_mem.1 m
  refine h1_mem.2 ⟨q1.comp hc, fun x y => (congrArg l (r.map_mul x y)).trans (q2 _ _), fun u o => q3 _ (Subgroup.mem_sInf.2 fun U ⟨h1, h2, ⟨e, h3⟩, h4⟩ =>
    Subgroup.mem_sInf.1 o (U.comap r) ⟨h1.comap r, h2.preimage hc, ?_, fun V a _ s b => h4 V (h V a) id _ fun x y => hr s x ▸ b x y⟩)⟩
  obtain ⟨i, -, k⟩ := (Nat.dvd_prime_pow Fact.out).1 (h3 ▸ U.relIndex_dvd_index_of_normal r.range)
  exact ⟨i, (U.index_comap r).trans k⟩
end ProPGrothendieck.AbsoluteGenusZero
