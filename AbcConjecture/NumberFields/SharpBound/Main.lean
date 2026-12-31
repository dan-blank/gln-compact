import AbcConjecture.NumberFields.SharpBound.AbcInequality
import AbcConjecture.NumberFields.TripleExponential.Main

namespace AbcNumberFields.Sharp
open E
def machineBound (b n k : ℕ) : ℕ := Three.lengthBound n (2 * k * EffectiveCorrespondence.dictionaryNatBound b n (20 * k ^ 4))
def templateSize (a s n k : ℕ) : ℕ := (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))
def localBound (F : ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a * n) n (templateSize a s n k) + 1) * templateSize a s n k
def homogBound (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2
def calcBound : ℕ → ℕ → ℕ → ℕ → ℕ := homogBound (localBound machineBound)

def logDepth (j : ℕ) : ℕ := 4 * j - j / 11 - 2
def depth (j : ℕ) : ℕ := 2 ^ logDepth j
def classes (j : ℕ) : ℕ := 600 * j
def unit (j : ℕ) : ℕ := 40 * (depth j + 1) ^ 2
def gainDegree (j : ℕ) : ℕ := 10 * unit j * (2 * logDepth j + 5)
def auxDegree (j : ℕ) : ℕ := 2 * gainDegree j + 77 * unit j
def size (j : ℕ) : ℕ := dataSize (classes j) (auxDegree j) (Elimination.elimBound 2 (depth j) (auxDegree j))
def heightBound (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := B (3 * classes j + 5) 2 (depth j + 1) (size j) + 2
end AbcNumberFields.Sharp

noncomputable section
namespace AbcNumberFields.Sharp
open E AbcFoundations

def Parameters : Prop := ∀ j : ℕ, 2 ≤ j → Gap j (classes j) (depth j) (gainDegree j) (auxDegree j) ∧ 1000 ≤ unit j ∧
  3 * classes j + 5 ≤ size j ∧ depth j + 1 ≤ size j
def TowerBound : Prop := ∀ j : ℕ, 2 ≤ j → heightBound calcBound j ≤ AbcVojtaHyperbolicity.tower 2 (36 * j + 107)

end AbcNumberFields.Sharp
