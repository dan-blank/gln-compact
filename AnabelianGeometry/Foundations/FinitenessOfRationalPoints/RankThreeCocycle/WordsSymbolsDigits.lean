import AnabelianGeometry.Foundations.FilteredGroupCocycles.Defs

namespace PadicSections
namespace B

abbrev WordCombination₃ (E : Type) := List E →₀ ℤ

abbrev WdP (p : ℕ) (E : Type) := List E →₀ ZMod p

def wordWeight {E : Type} (wt : E → ℕ) (l : List E) : ℕ := (l.map wt).sum

def Homog {E : Type} {R : Type} [Zero R] (d : ℕ) (f : List E →₀ R) : Prop :=
  ∀ l ∈ f.support, l.length = d

noncomputable def prj {E : Type} (d : ℕ) (f : WordCombination₃ E) : WordCombination₃ E := f.filter (fun l => l.length = d)

noncomputable def wordWeightPart₂ {E : Type} (wt : E → ℕ) (n : ℕ) (f : WordCombination₃ E) : WordCombination₃ E :=
  f.filter (fun l => wordWeight wt l = n)

noncomputable def red {E : Type} (p : ℕ) (f : WordCombination₃ E) : WdP p E :=
  Finsupp.mapRange (fun c : ℤ => (c : ZMod p)) (by simp) f

noncomputable def vec {E : Type} {R : Type} [Semiring R] (x : Fin 3 → E) (u : Fin 3 → R) :
    List E →₀ R := ∑ k, Finsupp.single [x k] (u k)

noncomputable def wordBracket₂ {E : Type} {R : Type} [Ring R] (x : Fin 3 → E) (u : Fin 3 → R)
    (f : List E →₀ R) : List E →₀ R :=
  ∑ k, u k • (f.mapDomain (fun l => x k :: l) - f.mapDomain (fun l => l ++ [x k]))

structure WeightedWordData (p : ℕ) (w₁ : ℕ) where
  E : Type
  fin : Fintype E
  dec : DecidableEq E
  wt : E → ℕ
  x : Fin 3 → E
  x_inj : Function.Injective x
  x_wt : ∀ k, wt (x k) = w₁
  wt_ge : ∀ e, w₁ ≤ wt e
  P : AddSubgroup (WordCombination₃ E)
  P_deg : ∀ f ∈ P, ∀ d, prj d f ∈ P
  P_wt : ∀ f ∈ P, ∀ n, wordWeightPart₂ wt n f ∈ P
  P_sat : ∀ f : WordCombination₃ E, (p : ℤ) • f ∈ P → f ∈ P
  P_T : ∀ e c, Finsupp.single [e] c ∈ P
  P_nil : ∀ f ∈ P, f [] = 0
  B1a : ∀ u : Fin 3 → ZMod p, u ≠ 0 → ∀ f : WdP p E, Homog 1 f → wordBracket₂ x u f = 0 →
    ∃ t : ZMod p, f = t • vec x u
  B1 : ∀ u : Fin 3 → ZMod p, u ≠ 0 → ∀ d, 2 ≤ d → ∀ f ∈ P, Homog d f →
    wordBracket₂ x u (red p f) = 0 → red p f = 0
  B3i : ∀ d, 2 ≤ d → ∀ h : WdP p E, Homog d h →
    (∀ k : Fin 3, ∃ f : WdP p E, h = wordBracket₂ x (Pi.single k 1) f) → h = 0
  LinearMapCondition : ∀ d, 2 ≤ d → ∀ θ : (Fin 3 → ZMod p) →ₗ[ZMod p] WdP p E,
    (∀ u, ∃ f ∈ P, Homog (d - 1) f ∧ θ u = wordBracket₂ x u (red p f)) → θ (Pi.single 0 1) = 0 →
    (d = 2 → ∃ c : ZMod p, ∀ u, θ u = c • wordBracket₂ x u (vec x (Pi.single 0 (1 : ZMod p)))) ∧
    (3 ≤ d → θ = 0)

attribute [instance] WeightedWordData.fin WeightedWordData.dec

end B
end PadicSections
