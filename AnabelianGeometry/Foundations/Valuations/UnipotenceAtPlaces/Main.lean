import AnabelianGeometry.Foundations.Valuations.UnipotenceAtPlaces.NonunitAtPlace

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PlaceResidueClaim

open FrobeniusLevelData Polynomial NilpotenceDefinitions FrobeniusIteratesInSpan LocalizedSubring ThetaIterateSubring NonunitAtPlace

variable {X : FrobeniusLevelData} {La : Finset X.A} {S : X.A}

def T (La : Finset X.A) (s f : X.K) (hs : s ∈ X.red '' (R0 X La : Set X.A))
    (hf : f ∈ X.red '' (R0 X La : Set X.A)) (hC : IsIntegralLiftChoice X La S) : Subring X.K where
  carrier := {z | ∃ g ∈ X.red '' (R0 X La : Set X.A), ∃ a b : ℕ, z * s ^ a * f ^ b = g}
  mul_mem' := by
    rintro z z' ⟨g, ⟨g1, hg1, rfl⟩, a, b, h⟩ ⟨g', ⟨g2, hg2, rfl⟩, a', b', h'⟩
    refine ⟨X.red (g1 * g2), ⟨_, mul_mem' hC hg1 hg2, rfl⟩, a + a', b + b', ?_⟩
    rw [map_mul]; linear_combination (z' * s ^ a' * f ^ b') * h + X.red g1 * h'
  one_mem' := ⟨1, ⟨1, one_mem hC, map_one _⟩, 0, 0, by simp⟩
  add_mem' := by
    rintro z z' ⟨g, ⟨g1, hg1, rfl⟩, a, b, h⟩ ⟨g', ⟨g2, hg2, rfl⟩, a', b', h'⟩
    obtain ⟨s1, hs1, rfl⟩ := hs
    obtain ⟨f1, hf1, rfl⟩ := hf
    refine ⟨X.red (g1 * s1 ^ a' * f1 ^ b' + g2 * s1 ^ a * f1 ^ b),
      ⟨_, add_mem (mul_mem' hC (mul_mem' hC hg1 (pow_mem' hC hs1 _)) (pow_mem' hC hf1 _))
        (mul_mem' hC (mul_mem' hC hg2 (pow_mem' hC hs1 _)) (pow_mem' hC hf1 _)), rfl⟩,
      a + a', b + b', ?_⟩
    simp only [map_add, map_mul, map_pow]
    linear_combination (X.red s1 ^ a' * X.red f1 ^ b') * h + (X.red s1 ^ a * X.red f1 ^ b) * h'
  zero_mem' := ⟨0, ⟨0, zero_mem _, map_zero _⟩, 0, 0, by simp⟩
  neg_mem' := by
    rintro z ⟨g, ⟨g1, hg1, rfl⟩, a, b, h⟩
    exact ⟨X.red (-g1), ⟨_, neg_mem hg1, rfl⟩, a, b, by rw [map_neg, ← h]; ring⟩

end PlaceResidueClaim
end Hzk
end G
end PadicSections
