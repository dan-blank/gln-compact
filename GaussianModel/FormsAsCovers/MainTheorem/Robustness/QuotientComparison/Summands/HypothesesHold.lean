import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Decision.TwistedSummands
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Moduli.UniformOverSums
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.OrderForm

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Inner.Folding

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Finset Maass Matrix Summit.Prime.Strong Summit.Weak.Cone Pairs
open Ground.Cell (limit)
open Robustness.Compare (Wish Facts)
open Robustness.Covers (Cvx)
open Robustness.Compare (cube)

variable {B : Ground} {P P₀ I κ F : Type} [Limit.Divisors P] [Limit.Divisors P₀] [Fintype κ] [DecidableEq κ] {d d₀ N W : ℕ} [NeZero d] [NeZero N] {𝕏 : Model P d} {𝕏₀ : Model P₀ d₀}
  {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter} {f : 𝕏.self.C →ₒ B.E} [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)]
  {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} {a Z : Deg H} {𝓑 : ∀ n, Submodule ℚ (𝕏.E n)}

theorem _root_.FormsAsCovers.Summit.Robustness.Compare.Facts.mono {J K : Type} [OpField K] {w : Wish 𝕏 H J} {M : RamanujanBound.GrMod (𝕏.self.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {V : Bool → _} {g : ∀ j, M ⟶ V j} {U m η δ}
    (k : Facts w g U m η) (le : η ≤ δ) : Facts w g U m δ := have l := ENNReal.ofReal_le_ofReal le
  ⟨k.onto, fun u i => (k.windows u i).imp fun _ => .imp_right fun k j a i => (k j a i).trans l, k.size, fun G u i a j => (k.fills G u i a j).trans (add_le_add l le_rfl),
    fun a i => (k.ties a i).mono l, fun i => (k.exact i).trans l⟩

def Summands.HasModulus (s : Summands N W H A h f κ c) (m : ℕ) (S : Set (Deg H)) (p E : Deg H) (V θ : ℝ) (ω : ℝ → ℝ) : Prop := ∀ (Γ : Robustness.Values.Bed H (s.O.𝕋 m)) ι, Γ.R.IsRowMatrixModel (total (s.leaf m)) ι →
  ∀ a ∈ S, ∀ t ≥ (0 : ℝ), Γ.R.dim (a + t • E) ≤ V ∧ ∀ x ∈ Set.Icc θ 1, Γ.R.Kernels (a + t • E) (x • p) (ω x)

set_option maxHeartbeats 1000000 in
theorem Summands.HaveFacts.exists_freeCoverSmallKernel [Countable I] {J : Type} {s : Summands N W H A h f κ c} {w : Wish 𝕏 H J} {Q Good m μ δ pull S rows p V θ ω} {e ε : ℝ} {low : 𝕏₀.Lower 𝕏 pull} {𝓒} {j : F → _} {ψ}
    (facts : s.HaveFacts w Q m Good μ δ) (site : ∀ l, (s.term l).Q.site = Q.site) (splits : B.SplitsAt 𝒰) (big : 𝕏.IsBig H) (consts : ∀ x, f x ∈ B.consts)
    (base : Robustness.Along.IsBase (Y := 𝕏.self) Z low S 𝓒) (filled : Robustness.Along.IsFilled Z (Robustness.Along.exps low 𝓒)) (along : ∀ l, (s.term l).IsAlong (Robustness.Along.exps low 𝓒) Z)
    (obeys : ∀ l, Robustness.Along.Obeys (s.term l).R j ψ ⊤) (value : ∀ y ∈ S, Lies (Q.site ⁻¹' B.sites)ᶜ y → ∃ x, j x = y ∧ Lies B.sitesᶜ (ψ x))
    (am : ∀ a ∈ w.rows, Weak.ample H a) (poles : ∀ o ∈ w.poles, ∃ t ≥ (0 : ℝ), t • Z = o) (modulus : s.HasModulus m rows p (e • Z) V θ ω) (e0 : 0 ≤ e) (ε0 : 0 < ε) (D : ℕ) :
    ∃ (𝒯 U : _) (Γ : Robustness.Values.Bed H (s.O.𝕋 m)) (ι Y : _), letI g := toHalf (s.pure m 𝒯) Sum.isLeft
      Good 𝒯 ∧
      (∀ a, Γ.R.dim a ≤ ∑ l, (s.leaf m l).Γ.R.dim a ∧ ∀ v ω, 0 ≤ ω → (∀ l, Weak.StrongHallCondition (s.O.χ m) (s.leaf m l).Γ.R a v ω) → Robustness.Values.Hall Γ.R a v (Fintype.card (κ ⊕ κ) * ω)) ∧
      Y ∈ Robustness.Link.monomials 𝕏 ↑((D : ℝ)⁻¹ • e • Z) ∧ Facts w g U ((d + 1) * μ + δ) ((2 * (d + 3) ^ 4 : ℕ) * δ) ∧ Robustness.Compare.FreeCoverSmallKernel w Γ ι g p rows (e • Z) D V θ ω Y ε ∧
      ∀ O : Robustness.Compare.Order 𝕏 H, O.Z = Z ∧ O.taken = Q.site ⁻¹' B.sites ∧ Weak.ample H O.p → (∀ x ∈ O.base, Transport.ground 𝕏.self x ∈ S) →
        (∀ l, ∀ z ∈ O.𝒵, ∀ ⦃a b : Deg H⦄, Cvx a → Cvx b → ∀ t ∈ 𝕏.self.all.sec ↑(b - a - z), (s.term l).R.on (s.cell l) m a b (fun _ => t) = 0) →
        Robustness.Compare.Still w O g U ∧ ∃ V, Robustness.Compare.BaseSurjectionDatum ι (fun j a => ((g j).app a).hom.ker) U w.all O V := by
  obtain ⟨𝒯, U, good, inv, facts, each⟩ := facts
  have cZ : Cvx Z := base.cvx
  obtain ⟨Γ, ι, of, bed, less⟩ := exists_hall_of_firm (s.pure m 𝒯)
  obtain ⟨Y, mem, step⟩ := Summands.exists_step big along filled cZ inv am (x := (D : ℝ)⁻¹ * e) (by positivity) ε0
  rw [mul_smul] at mem step
  refine ⟨𝒯, _, Γ, ι, Y, good, less, mem, facts, ⟨of, fun j a g => bed _ _ _ (liesOn_ker _ _ g j), modulus Γ ι of _, fun a i x x0 => ?_, 
    ⟨FormsAsCovers.Summit.Robustness.Degrees.monomials_central mem, mem.2 _⟩, ?_⟩, ?_⟩
  · have near {ε : NNReal} (z : 0 < ε) := StrongRankDescent.finite_of_off ((Summands.exists_step big along filled cZ inv am (mul_nonneg x0 e0) (ε := ε) z).choose_spec.2 a i 0 le_rfl)
    simp only [ENNReal.ofReal_coe_nnreal] at near; rw [zero_smul, add_zero, mul_smul] at near
    exact congrArg ENNReal.toReal (le_antisymm (ENNReal.le_of_forall_pos_le_add fun _ z _ => (near z).2) (ENNReal.le_of_forall_pos_le_add fun _ z _ => (near z).1))
  · rintro _ ⟨a, i, x, x0, rfl⟩; rw [smul_smul x]; exact step a i _ (mul_nonneg x0 e0)
  rintro O ⟨rfl, taken, ap⟩ ground kills
  exact ⟨Summands.still big along filled cZ inv taken poles am (each along) kills,
    Summands.exists_baseSurjectionDatum_summands site splits big consts inv taken ap base ground along obeys (taken ▸ value) (each along) bed⟩

structure Bundle.IsOver (b : Bundle N W H A h f) (Q : Inner 𝕏.self H A) {pull} (low : 𝕏₀.Lower 𝕏 pull) (𝓒 : ∀ n, Submodule ℚ (𝕏₀.E n)) (j : F → 𝕏.self.Fn) (ψ : F → B.E) (Z : Deg H) : Prop where
  site : b.Q.site = Q.site
  along : ∀ t > (0 : ℝ), b.IsAlong (Robustness.Along.exps low 𝓒) (t • Z)
  obeys : Robustness.Along.Obeys b.R j ψ ⊤

def Summands.Supplies (s : Summands N W H A h f κ c) (m : ℕ) (𝒯 : κ ⊕ κ → Set (Deg H)) (O : Robustness.Compare.Order 𝕏 H) (a g : Deg H) (C η θ : ℝ) : Prop :=
  ∃ (W' : Bool → _) (e : ∀ j, W' j ⟶ half (s.pure m 𝒯) Sum.isLeft j) (S : Robustness.Compare.LatticeWithQuotients O (s.O.𝕋 m) (fun j => RamanujanBound.GrMod.twist (W' j) g) C η θ),
    (∀ j a, Function.Surjective ((S.g j).app a).hom) ∧
    (∀ j b, Function.Injective ((e j).app b).hom ∧ ((e j).app b).hom.range = ((Products.GradedSubmodules.gen (M := total (s.pure m 𝒯)) (a := a) ⊤).1 b).map ((toHalf (s.pure m 𝒯) Sum.isLeft j).app b).hom) ∧
    ∀ b, S.Γ.R.dim b ≤ ∑ l, (s.leaf m l).Γ.R.dim (b + g) ∧ ∀ v ω, 0 ≤ ω → (∀ l, Weak.StrongHallCondition (s.O.χ m) (s.leaf m l).Γ.R (b + g) v ω) → Robustness.Values.Hall S.Γ.R b v (Fintype.card (κ ⊕ κ) * ω)

def Summands.Serves {ι : Type} (s : Summands N W H A h f κ c) (m : ℕ) (Good : (κ ⊕ κ → Set (Deg H)) → Prop)
    (Q : Inner 𝕏.self H A) (S : Set 𝕏.self.Fn) (𝒳 : Finset (ℝ × ℝ × ℝ)) (w q g u E : Deg H) (D : ℕ) (𝓛 : ι → Deg H × 𝕏.F)
    (σ y C η θ : ℝ) : Prop := ∀ ρ > (0 : ℝ),
  ∃ 𝒯, Good 𝒯 ∧
  ∃ Y ∈ Robustness.Link.monomials 𝕏 ↑((D : ℝ)⁻¹ • E), ∀ O, Robustness.Compare.Grid O 𝒳 w q u E ρ D Y 𝓛 → O.p = σ⁻¹ • O.k ∧ O.taken = Q.site ⁻¹' B.sites →
    (∀ x ∈ O.base, Transport.ground 𝕏.self x ∈ S) → (∀ l, ∀ z ∈ O.𝒵, ∀ ⦃a b : Deg H⦄, Cvx a → Cvx b → ∀ t ∈ 𝕏.self.all.sec ↑(b - a - z), (s.term l).R.on (s.cell l) m a b (fun _ => t) = 0) →
    s.Supplies m 𝒯 O ((2 * σ)⁻¹ • w + (2 : ℝ)⁻¹ • g) ((4 : ℝ) • g + y • E) C η θ

end FormsAsCovers.Summit.Prime.Inner.Folding
