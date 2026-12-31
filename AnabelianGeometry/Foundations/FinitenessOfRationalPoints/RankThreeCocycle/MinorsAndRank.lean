import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.WordsSymbolsDigits

namespace PadicSections
namespace B
namespace NormalFormDeepening

theorem inv_mod (p : ℕ) [Fact p.Prime] (R : ℕ) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a) :
    ∃ s : ℤ, (p : ℤ) ^ R ∣ s * a - 1 := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out)
  obtain ⟨x, y, h⟩ : IsCoprime ((p : ℤ) ^ R) a :=
    ((hpz.irreducible.coprime_iff_not_dvd).2 ha).pow_left
  exact ⟨y, ⟨-x, by linear_combination h⟩⟩

end NormalFormDeepening
end B
end PadicSections
