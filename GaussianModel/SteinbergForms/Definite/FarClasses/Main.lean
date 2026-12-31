import GaussianModel.SteinbergForms.Definite.FarClasses.TwoPrimeAgreement
import GaussianModel.SteinbergForms.Definite.FarClasses.Parameters
import GaussianModel.SteinbergForms.Definite.FarClasses.Frobenius

noncomputable section
namespace SteinbergForms.Definite.Far
open GaussianFoundations GaussianFoundations.Ideles Maass Filter Topology Crossing Crossing.Fibres MeasureTheory
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {N : Wide} {𝓘 : Pool N} {e : LeafGroup → ℝ} {c : NNReal}
  (seen : 𝓘.Seen e) (test : IsTest N e) (zero : ∫ u, e u = 0) (pos : c ≠ 0) (map : volume.map Full.toGc = c • volume)
include seen test zero map

theorem Pool.Seen.wild : ∃ (x : _) (h : _) (g : NormOneGroup D FullAdeleRing), 𝓘.φ x (g * h) ≠ 𝓘.φ x h := by
  obtain ⟨x, y, ne⟩ := seen.ne
  contrapose! ne with same
  have k (h) (g : NormOneGroup D FullAdeleRing) : 𝓘.φ y (h * g) = 𝓘.φ y h := by simpa using same y h (G.conj h g)
  have : ∫ g, e (Full.toGc g) = 0 := by
    rw [← integral_map Full.isOpenQuotientMap_toGc.continuous.aemeasurable test.continuous.aestronglyMeasurable, map, integral_smul_nnreal_measure, zero, smul_zero]
  simp only [Pool.gram, corr, act, k (_ * 1), integral_mul_const, integral_complex_ofReal, this]; simp

end SteinbergForms.Definite.Far
