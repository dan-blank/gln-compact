import GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Statement
import GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Homogeneity
import GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Existence

namespace FormsAsCovers.Summit.Exact
open Grand NumberField Filter FormsAsCovers.Infinity FormsAsCovers.Infinity.Pole Set
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (Pair IsGauss IsChains)
open FormsAsCovers.Infinity.True (IsBasic IsFamily)
open Real (exp)
variable {P : Type} [Divisors P] {n N o : ℕ} {V : P → ℝ}

section
variable {κ κ' : TheoryConstantsCost} {ζ : Class P} {z Q : P → ℝ} {H Z : P × ℝ → ℝ} {m : ℕ} (le : κ ≤ κ')
include le

theorem eventually_lower {Φ : Tests.Sheaves P → Prop} (h : ∀ᶠ T in (Near.Copy.whole P).rich, Fit κ' T → Φ T) : ∀ᶠ T in (Near.Copy.whole P).rich, ∀ f : Fit κ T, Φ (raise T (f.le le)) :=
  let ⟨_, sub, count, k⟩ := Tests.Space.exists_countable_of_eventually_rich h
  ((eventually_countable_ball count).2 fun _ m => Tests.Space.eventually_nef (sub m)).mono fun T rich f => k (raise T (f.le le)) rich (f.raise le)

theorem IsSlim.lower {Ω θ a b} (h : IsSlim Q Ω θ H Z κ' m a b) : IsSlim Q Ω θ H Z κ m a b := fun Y _ σ s C concavity on =>
  (eventually_lower le (h Y σ s C concavity on)).mono fun _ h f R a b N c d ε p => (h f R a b N c d ε p).mono fun _ h _ _ _ t n =>
    funext (op_raise (f.le le) t _) ▸ (isTest_raise (l := f.le le)).1 (h (isTest_raise.2 t) (isTest_raise.2 n))

theorem Class.IsDeep.lower {t} (h : ζ.IsDeep z V t H Z κ' m) : ζ.IsDeep z V t H Z κ m :=
  ⟨h.1.imp fun _ h l deep R one => let ⟨θ, p, A, N, h⟩ := h l deep R one
    ⟨θ, p, A, N, fun Y _ σ s => (eventually_lower le (h Y σ s)).mono fun _ h f a N b c => (h f a N b c).mono fun _ h χ t M on => op_raise (f.le le) t _ M ▸ h χ (isTest_raise.2 t) M on⟩,
    h.2.imp fun _ h Q low l => (h Q low l).lower le, fun ε p => (h.3 ε p).mono fun _ => .imp fun _ h Q low => (h Q low).lower le⟩

theorem IsSteady.lower [HasField n] {pr : P → Pair n} {Ω θ} (h : IsSteady pr Q Ω θ H κ' m) : IsSteady pr Q Ω θ H κ m := fun ε p => (h ε p).mono fun _ h g Y _ ρ σ r s e C concavity on =>
  (eventually_lower le (h g Y ρ σ r s e C concavity on)).mono fun _ h f R a b c => (h f R a b c).mono fun _ h _ _ _ t n =>
    funext (op_raise (f.le le) t _) ▸ (isTest_raise (l := f.le le)).1 (h (isTest_raise.2 t) (isTest_raise.2 n))

theorem Class.IsLean.lower (h : ζ.IsLean z V H Z κ' m) : ζ.IsLean z V H Z κ m := by
  have near {Y} {T : Tests.Sheaves Y} {C θ a b} (f : Fit κ T) (h : NormLocal (raise T (f.le le)) C θ a b) : NormLocal T C θ a b := fun _ _ _ M t n on =>
    op_raise (f.le le) t _ M ▸ h (isTest_raise.2 t) (isTest_raise.2 n) on
  have norm {Y} {T : Tests.Sheaves Y} {S θ a} (f : Fit κ T) (h : Near.NormOn (raise T (f.le le)) S θ a) : Near.NormOn T S θ a := fun _ _ t M on =>
    op_raise (f.le le) t _ M ▸ h (isTest_raise.2 t) on
  exact ⟨h.1.imp fun _ h R one ε p => (h R one ε p).imp fun _ => .imp_right <| .imp fun _ h Y _ σ s C concavity on =>
      (eventually_lower le (h Y σ s C concavity on)).mono fun _ h f a b R c d t e g => (h f a b R c d t e g).mono fun _ => near f,
    fun δ i R one ε p Y _ σ s => (eventually_lower le (h.2 δ i R one ε p Y σ s)).mono fun _ h f a b => (h f a b).mono fun _ => norm f,
    h.3.imp fun _ h R one ε p => (h R one ε p).imp fun _ => .imp_right <| .imp fun _ => .imp fun _ h Y _ σ s C concavity on =>
      (eventually_lower le (h Y σ s C concavity on)).mono fun _ h f a b N c d t e g => (h f a b N c d t e g).mono fun _ => .imp fun _ h =>
        ⟨near f h.1, norm f h.2.1, h.2.2.mono fun _ h χ M t => op_raise (f.le le) t _ M ▸ h χ M (isTest_raise.2 t)⟩,
    h.4.imp fun _ h ε p => (h ε p).imp fun _ h Y _ σ s => (eventually_lower le (h Y σ s)).mono fun _ h f R a b => (h f R a b).imp (norm f) (·.mono fun _ => norm f)⟩

noncomputable def Class.Purity.lower (h : ζ.Purity z V H Z κ' m) : ζ.Purity z V H Z κ m :=
  { h with
    norm := by
      obtain ⟨B, pB, k⟩ := h.norm
      refine ⟨B, pB, fun Y _ σ s => ?_⟩
      filter_upwards [eventually_lower le (k Y σ s)] with T k f R a b j _ _ t M _
      exact op_raise (f.le le) t _ M ▸ k f R a b j (isTest_raise.2 t) trivial
    lean := h.lean.imp fun _ => .imp_right fun h l Y _ σ s C concavity on => (eventually_lower le (h l Y σ s C concavity on)).mono fun _ h f R a n b c R₀ d e t p dom ε q =>
      (h f R a n b c R₀ d e t p dom ε q).mono fun _ h _ _ _ M x y u => op_raise (f.le le) x _ M ▸ h (isTest_raise.2 x) (isTest_raise.2 y) u }

theorem Class.IsCauchy.lower (h : ζ.IsCauchy V H Z κ' m) : ζ.IsCauchy V H Z κ m := fun ε p => (h ε p).imp fun _ h Y _ σ s =>
  (eventually_lower le (h Y σ s)).mono fun _ h f R a b i c j d _ _ t M on => by exact op_raise (f.le le) t _ M ▸ h f R a b i c j d (isTest_raise.2 t) on

theorem Class.HasSmallDefect.lower [HasField n] {pr : P → Pair n} (h : ζ.HasSmallDefect pr V H Z κ') : ζ.HasSmallDefect pr V H Z κ := fun R one ε p =>
  (h R one ε p).imp fun _ => .imp_right <| .imp fun _ h => h.mono fun _ h => h.mono fun _ h i Y _ ρ σ e => (eventually_lower le (h i Y ρ σ e)).mono fun _ h f N a b c =>
    (h f N a b c).mono fun _ h χ M t => op_raise (f.le le) t _ M ▸ h χ M (isTest_raise.2 t)

theorem Class.HasGraphs.lower [HasField n] {pr : P → Pair n} {g} : ζ.HasGraphs pr z V g H Z κ' m → ζ.HasGraphs pr z V g H Z κ m :=
  .imp fun _ => .imp_right fun h β i => (h β i).imp fun _ h Q low w p l s => (h Q low w p l s).imp (·.lower le) (.imp (·.lower le) (.imp (·.lower le) (.imp (·.lower le)
    fun h ε p => (h ε p).mono fun _ => (·.lower le))))

end

variable (n) in
theorem exists_anomaly : ∃ f, ∀ c : Chain n, max (c.G f) 0 = c.z := ⟨-(Real.log 2)⁻¹ • _, fun c => .symm <| by
  rw [Chain.z, Chain.anomaly, div_eq_inv_mul, mul_max_of_nonneg _ _ (by positivity), mul_zero, map_smul, smul_eq_mul, neg_mul, mul_neg]⟩

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {pr : P → Pair n}

variable [NeZero n] [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) {K' : Patch.Complexify (Graph.base n) 1} (rot : K'.rot = Graph.GraphBandOrders.acting (Graph.base n) i)
  {ε : ℝ} {ψ : ℝ → ℝ} {A : TubeFamily N pr ε} (band : A.IsBand o ψ V) (near : ∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) (one : ψ ≤ 1)
include hi two rot band near one

end FormsAsCovers.Summit.Exact
