import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

def D3 : Prop :=
  ∀ (R : ℕ) (o : ℤ), 2 ≤ R → ¬ ((R : ℤ) - 1 ∣ o) →
    ∃ b₀ : ℤ, (fun be : ℤ => ⌈((be - o : ℤ) : ℚ) / R⌉) b₀ = b₀ ∧
      (∀ b, (fun be : ℤ => ⌈((be - o : ℤ) : ℚ) / R⌉) b = b → b = b₀) ∧
      ∀ be : ℤ, ∃ N : ℕ, (fun be : ℤ => ⌈((be - o : ℤ) : ℚ) / R⌉)^[N] be = b₀

end Hzk
end G
end PadicSections
