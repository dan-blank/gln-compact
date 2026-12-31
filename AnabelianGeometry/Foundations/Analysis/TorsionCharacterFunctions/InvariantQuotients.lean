import AnabelianGeometry.Foundations.Analysis.TorsionCharacterFunctions.BoundedFunctionsLattice

noncomputable section
namespace PadicSections
namespace G
namespace Kal
open Matrix Polynomial
variable {l : ℕ} [Fact l.Prime] {g : ℕ}
abbrev J (g : ℕ) : Type := Fin g × Bool
abbrev T0 (l : ℕ) [Fact l.Prime] (g : ℕ) : Type := J g → ℤ_[l]
def dd (t : Tor l (T0 l g)) (i : J g) : Kb l := t.1 (Pi.single i 1) - 1
def ct (t : Tor l (T0 l g)) (i : J g) : Kb l := if i.2 then -dd t (i.1, false) else dd t (i.1, true)
def tw {ι : Type} [Fintype ι] (R : Matrix ι ι ℤ_[l]) (t : Tor l (ι → ℤ_[l])) : Tor l (ι → ℤ_[l]) := pb (Matrix.mulVecLin R).toAddMonoidHom 1 t
def RootsHaveWeilWeight (P : (Kb l)[X]) (p : ℕ) (w : ℤ) : Prop := ∀ x, P.IsRoot x → IsWeilNumberOfWeight x p w
structure FoxMatrixLiftData (l : ℕ) [Fact l.Prime] (g : ℕ) (G G₀ : Type) [Group G] [TopologicalSpace G] [Group G₀] [TopologicalSpace G₀] where
  π : G →* G₀
  Fr : G₀ → ℕ → Prop
  ρ : G →* Matrix (J g) (J g) ℤ_[l]
  a : G → Tor l (T0 l g) → Matrix (J g) (J g) (Kb l)
  v : G → Tor l (T0 l g) → Kb l
  cπ : Continuous π
  oπ : IsOpen (π.range : Set G₀)
  qp : CharactersDeterminedByWeight l Fr
  cρ : Continuous ρ
  bd : ∀ γ, (∀ i j, Bd ⊥ 1 fun t => a γ t i j) ∧ Bd ⊥ 1 (v γ)
  ca : ∀ t, Continuous fun γ => a γ t
  mul : ∀ γ δ t, a (γ * δ) t = a γ t * a δ (tw (ρ γ) t)
  one : ∀ t, a 1 t = 1
  at1 : ∀ γ, a γ 1 = (ρ γ).map (algebraMap ℤ_[l] (Kb l))
  hc : ∀ γ t, a γ t *ᵥ ct (tw (ρ γ) t) = v γ t • ct t
  hd : ∀ γ t, dd t ᵥ* a γ t = dd (tw (ρ γ) t)
  ker : ∀ γ, π γ = 1 → ρ γ = 1 ∧ ∀ t, ∃ w, a γ t = 1 + vecMulVec (ct t) w
  w1 : ∀ γ p, Fr (π γ) p → IsWeilNumberOfWeight (v γ 1) p 2 ∧ (ρ γ).det ^ 2 = (p : ℤ_[l]) ^ (2 * g) ∧ RootsHaveWeilWeight (a γ 1).charpoly p 1 ∧ ∃ n : ℤ, (ρ γ).trace = n
  wt : ∀ γ p (j : ℕ) t, Fr (π γ) p → 1 ≤ j → t ≠ 1 → tw (ρ (γ ^ j)) t = t →
    ∃ P : (Kb l)[X], (a (γ ^ j) t).charpoly = (X - C (v (γ ^ j) t)) * (X - 1) * P ∧ RootsHaveWeilWeight P p j
variable {G G₀ : Type} [Group G] [TopologicalSpace G] [Group G₀] [TopologicalSpace G₀] {ι : Type} [Fintype ι] [DecidableEq ι]
end Kal
end G
end PadicSections
