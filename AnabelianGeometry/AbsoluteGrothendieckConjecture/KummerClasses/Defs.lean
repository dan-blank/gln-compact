import Mathlib
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity
open NumberField IsDedekindDomain
noncomputable section

def Hat (k : Type) [Field k] : Type :=
  {x : ℕ+ → kˣ // ∀ M N : ℕ+, M ∣ N → ∃ z : kˣ, x N = x M * z ^ (M : ℕ)}

variable {k : Type} [Field k] [NumberField k]
def IsImageOfUnit (x : Hat k) (y : kˣ) : Prop := ∀ M : ℕ+, ∃ z : kˣ, x.1 M = y * z ^ (M : ℕ)
def ord (v : HeightOneSpectrum (𝓞 k)) (y : kˣ) : ℤ := - WithZero.log (v.valuation k (y : k))
def Val (x : Hat k) : Prop := ∃ n : HeightOneSpectrum (𝓞 k) →₀ ℤ,
  ∀ (v : HeightOneSpectrum (𝓞 k)) (M : ℕ+), ord v (x.1 M) ≡ n v [ZMOD ((M : ℕ) : ℤ)]
def IsDegreeOrHalfDegree (k : Type) [Field k] [NumberField k] (e : ℕ) : Prop := e = Module.finrank ℚ k ∨
  ∃ k1 : IntermediateField ℚ k, IsCMField k1 ∧ 2 * e = Module.finrank ℚ k
def Thin (S : Set ℕ) : Prop :=
  Filter.Tendsto (fun s : ℝ => (∑' r : S, ((r : ℕ) : ℝ) ^ (-s)) / Real.log (1 / (s - 1)))
    (nhdsWithin 1 (Set.Ioi 1)) (nhds 0)

end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity
