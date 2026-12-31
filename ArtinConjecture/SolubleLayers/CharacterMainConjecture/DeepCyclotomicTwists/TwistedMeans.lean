import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.Defs
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaussSum
noncomputable section
namespace ArtinSoluble.C.Deep
open Filter Topology IsUltrametricDist
open PadicHodge hiding io
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] {γ : Γ p} {ω ζ ρ x : Qp p} {q m l i d j : ℕ} {r r' : ℝ} {S S' : Set (Qp p)}
open PhiModuleTheory.T.CyclotomicGenerator (IsTowerGenerator one_lt_p)
open Finset

def res (γ : Γ p) (ω : Qp p) (q : ℕ) (x : Qp p) : Qp p := ∑ i ∈ range q, ω ^ i * (γ ^ i) x

variable (p) in
def bound (n j : ℕ) : ℝ := √p ^ n * (p ^ n) ^ j / ‖(j ! : Qp p)‖

def Small (j : ℕ) (r : ℝ) (S : Set (Qp p)) : Prop :=
  ∀ᶠ γ : Γ p in 𝓝 1, ∀ m, IsTowerGenerator ⊤ m γ → ∀ᶠ n in atTop, ∀ ω : Qp p, ω ^ p ^ (n - m) = 1 → ∀ x ∈ S,
    ∀ᶠ q in atTop, ‖res γ ω q ! x‖ ≤ r * bound p n j * (‖(q ! : Qp p)‖ / p ^ m)

theorem Small.mono (h : Small j r S) (l : S' ⊆ S) : Small j r S' :=
  Eventually.mono h fun _ h m g => (h m g).mono fun _ h ω o x hx => h ω o x (l hx)

def IsRoot (ζ a : Qp p) : Prop := (∃ l, ζ ^ p ^ l = 1) ∧ ∀ l, ζ ^ p ^ l = 1 → ‖a‖ ≤ p ^ l

end ArtinSoluble.C.Deep
