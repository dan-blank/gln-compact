import GaussianModel.Foundations.Statement.Curves
import GaussianModel.Foundations.Orbits.Main
import GaussianModel.Foundations.CodesAndCurves.CodesAnyClasses
import GaussianModel.Foundations.RiemannRoch.Main
import GaussianModel.Foundations.Limit.Main
import GaussianModel.Foundations.Places.Main
import GaussianModel.Foundations.Sheaves.Main

namespace GaussianFoundations
open Filter Probe RiemannRochFamily Statement
variable {Z : Flow} {π : Primes Z} {L : Lin} [World L]

theorem RiemannRochFamily.Family.Derived.after {F G H : Family Z} (h : F.Derived G) (d : G.Derived H) : F.Derived H := by
  induction d with
  | refl => exact h
  | limit G H ξ Λ _ t ih => exact .limit G H ξ Λ ih t
  | extension G H φ _ c e ih => exact .extension G H φ ih c e

def RiemannRochFamily.Family.Solution.ofCopies {L' : Lin} [World L'] {𝒰} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L') {A : Z → L.Sub Unit} {A'}
    (t : ∀ z, Λ.To (fun _ => A z) (A' z)) (G : Family.Solution ⟨L', A'⟩) : Family.Solution ⟨L, A⟩ :=
  { G with derived_term := fun n => .after (.copies Λ t) (G.derived_term n), swaps := fun h => G.swaps (Λ.hasSwaps_neutral fun _ => h) }

theorem Code.exists_solution (c : Code L π) : ∃ (G : Family.Solution ⟨L, c.A⟩) (c' : Code G.L π), c'.A = G.A ∧ (c.A.Injective →
    ∃ X : Curve G.L Z, X.C = G.Λ.constants ∧ X.A = G.A ∧ (c.Lipschitz → c'.Lipschitz ∧ X.Lipschitz)) := by
  obtain ⟨b, f, lip, ⟨W⟩⟩ := c.exists_windows
  obtain ⟨L₁, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => by simp
  obtain ⟨A, t, f₁⟩ := b.exists_limit Λ (A := fun _ => c.A) (C := fun _ => b.height) (by simpa) tendsto_const_nhds
  let F : Family Z := ⟨L₁, A⟩
  have rich : Rich b Neutral F.A := W.rich f Λ t
  have heir : c.InheritsDistanceBounds c.A F.A := .derived (F := ⟨L, c.A⟩) .self (.copies Λ t)
  obtain ⟨G⟩ := RiemannRoch.out F <| rich.linear <| have ⟨c₁, e, _⟩ := heir.exists_code f f₁; e ▸ c₁.le_ht
  have rich := rich.solution G
  obtain ⟨c', e, lip', -⟩ := (heir.derived G.derived).exists_code f rich.1
  refine ⟨G.ofCopies Λ t, c', e, fun inj => ?_⟩
  obtain ⟨X, eC, eX, l⟩ := rich.exists_curve (f.injective rich.1 inj) G.sections.some fun u n g z K h =>
    e ▸ c'.rk_translate g z (G.Λ.constants.neutral h) u
  exact ⟨X, eC, eX, fun h => ⟨lip' h, l (lip h)⟩⟩

theorem Sections.rest [Sheaves L] {C : Constants L} {A : Z → L.Sub Unit} (σ : Sections C A) : RiemannRochSectionProperties σ :=
  ⟨fun _ _ _ => σ.Γ_tens, fun f _ _ _ _ => σ.generation_le f, fun f _ _ _ => σ.exc_weightedSections_map_le_H1 f⟩

namespace Curve
open Sheaf Places MeasureTheory
variable [Sheaves L] [Places L] [RegularDivisors L] (c : Curve L Z) [MovingDivisors c] [Graphs c]

theorem isBump_bump [GraphBoxes c] [GraphHeights c] {t} (l : c.S.t₁ < t) (l' : t < c.S.γ) : c.IsBump (c.S.bump t) := by
  refine ⟨c.S.isProfile_bump l, c.S.continuous_bump l, c.S.integral_bump_pos l l', ?_, 450 * c.S.C₀ ^ 2,
    fun h p z k => by simpa using GraphHeights.out (c := c) (k := k) z l l' p k.cast_nonneg le_rfl⟩
  conv_lhs => rw [← GraphBoxes.adj_bump l]
  simp [Flow.adj, (Z.exp_pos _).ne', integral_inv_eq_self]

end Curve

end GaussianFoundations
