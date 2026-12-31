import AnabelianGeometry.Foundations.FilteredGroupCocycles.Defs
import AnabelianGeometry.Foundations.FilteredGroupCocycles.ProPPresentation

namespace PadicSections
namespace MagnusFiltration

open Matrix

abbrev IntWordComb (E : Type) := List E →₀ ℤ

abbrev ModPWordComb (p : ℕ) (E : Type) := List E →₀ ZMod p

def listWeight {E : Type} (wt : E → ℕ) (l : List E) : ℕ := (l.map wt).sum

def M3Homog {E : Type} {R : Type} [Zero R] (d : ℕ) (f : List E →₀ R) : Prop :=
  ∀ l ∈ f.support, l.length = d

noncomputable def wordLengthPart {E : Type} (d : ℕ) (f : IntWordComb E) : IntWordComb E := f.filter (fun l => l.length = d)

noncomputable def wordWeightPart {E : Type} (wt : E → ℕ) (n : ℕ) (f : IntWordComb E) : IntWordComb E :=
  f.filter (fun l => listWeight wt l = n)

noncomputable def wordCombModP {E : Type} (p : ℕ) (f : IntWordComb E) : ModPWordComb p E :=
  Finsupp.mapRange (fun c : ℤ => (c : ZMod p)) (by simp) f

noncomputable def letterSpanElement {E : Type} {R : Type} [Semiring R] (x : Fin 3 → E) (u : Fin 3 → R) :
    List E →₀ R := ∑ k, Finsupp.single [x k] (u k)

noncomputable def wordBracket {E : Type} {R : Type} [Ring R] (x : Fin 3 → E) (u : Fin 3 → R)
    (f : List E →₀ R) : List E →₀ R :=
  ∑ k, u k • (f.mapDomain (fun l => x k :: l) - f.mapDomain (fun l => l ++ [x k]))

structure WordLinearData (p : ℕ) (w₁ : ℕ) where
  E : Type
  fin : Fintype E
  dec : DecidableEq E
  wt : E → ℕ
  x : Fin 3 → E
  x_inj : Function.Injective x
  x_wt : ∀ k, wt (x k) = w₁
  wt_ge : ∀ e, w₁ ≤ wt e
  P : AddSubgroup (IntWordComb E)
  P_deg : ∀ f ∈ P, ∀ d, wordLengthPart d f ∈ P
  P_wt : ∀ f ∈ P, ∀ n, wordWeightPart wt n f ∈ P
  P_sat : ∀ f : IntWordComb E, (p : ℤ) • f ∈ P → f ∈ P
  P_T : ∀ e c, Finsupp.single [e] c ∈ P
  P_nil : ∀ f ∈ P, f [] = 0
  B1a : ∀ u : Fin 3 → ZMod p, u ≠ 0 → ∀ f : ModPWordComb p E, M3Homog 1 f → wordBracket x u f = 0 →
    ∃ t : ZMod p, f = t • letterSpanElement x u
  B1 : ∀ u : Fin 3 → ZMod p, u ≠ 0 → ∀ d, 2 ≤ d → ∀ f ∈ P, M3Homog d f →
    wordBracket x u (wordCombModP p f) = 0 → wordCombModP p f = 0
  B3i : ∀ d, 2 ≤ d → ∀ h : ModPWordComb p E, M3Homog d h →
    (∀ k : Fin 3, ∃ f : ModPWordComb p E, h = wordBracket x (Pi.single k 1) f) → h = 0
  LinearMapCondition : ∀ d, 2 ≤ d → ∀ θ : (Fin 3 → ZMod p) →ₗ[ZMod p] ModPWordComb p E,
    (∀ u, ∃ f ∈ P, M3Homog (d - 1) f ∧ θ u = wordBracket x u (wordCombModP p f)) → θ (Pi.single 0 1) = 0 →
    (d = 2 → ∃ c : ZMod p, ∀ u, θ u = c • wordBracket x u (letterSpanElement x (Pi.single 0 (1 : ZMod p)))) ∧
    (3 ≤ d → θ = 0)

attribute [instance] WordLinearData.fin WordLinearData.dec

end MagnusFiltration
end PadicSections
