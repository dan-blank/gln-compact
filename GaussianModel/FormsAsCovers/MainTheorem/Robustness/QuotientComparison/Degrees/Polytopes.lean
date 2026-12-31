import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Degrees.Main

namespace FormsAsCovers.Summit.Robustness.Degrees

open Grand Set Link

variable {P₀ P : Type} [Limit.Divisors P₀] [Limit.Divisors P] {d₀ d : ℕ} {X₀ : Summit.Model P₀ d₀} {X : Summit.Model P d} {D E : P → ℝ}

theorem eventually_exists_isPolytope (h : IsPoly X D) : ∀ᶠ n in Filter.atTop, ∃ Q, IsPolytope Q ∧ Q ∘ X.val n = D := by
  obtain ⟨m, Q, q, rfl⟩ := h
  filter_upwards [Filter.eventually_ge_atTop m] with n l
  obtain ⟨f, -, e⟩ := X.mono l
  exact ⟨_, q.comp f, funext fun p => congrArg Q (e p)⟩

theorem poly_add (h : IsPoly X D) (k : IsPoly X E) : IsPoly X (D + E) := by
  obtain ⟨n, ⟨Q, q, rfl⟩, R, r, rfl⟩ := ((eventually_exists_isPolytope h).and (eventually_exists_isPolytope k)).exists
  exact ⟨n, _, q.add r, rfl⟩

theorem poly_smul (h : IsPoly X D) {t : ℚ} (z : 0 ≤ t) : IsPoly X ((t : ℝ) • D) := by
  obtain ⟨n, Q, q, rfl⟩ := h
  exact ⟨n, _, q.smul z, rfl⟩

theorem poly_pull {ρ} (f : X₀.Hom X (· ∘ ρ)) {D} (h : IsPoly X₀ D) : IsPoly X (D ∘ ρ) := by
  obtain ⟨n, Q, q, rfl⟩ := h
  exact ⟨n, _, q.comp (f.exp n), funext fun p => congrArg Q (AddMonoidHom.ext fun φ => congrFun (f.val n φ) p)⟩

theorem exists_corners (h : IsPoly X D) : ∃ (n : ℕ) (κ : Type) (_ : Fintype κ) (_ : Nonempty κ) (v : κ → X.E n), Exact.HasCorners v D := by
  have cv := h.isConvex
  obtain ⟨n, _, ⟨s, ne, rfl⟩, rfl⟩ := h
  exact ⟨n, s, inferInstance, ne.to_subtype, (↑), cv, fun p => ⟨let ⟨a, m, k⟩ := Finset.exists_mem_eq_sup' ne (X.val n p); ⟨⟨a, m⟩, k.symm⟩, forall_mem_range.2 fun i => Finset.le_sup' (X.val n p) i.2⟩⟩

end FormsAsCovers.Summit.Robustness.Degrees
