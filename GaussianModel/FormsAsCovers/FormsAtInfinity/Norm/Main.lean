import GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.GreenForms

noncomputable section

namespace FormsAsCovers.Infinity.Norm.Atlas

open Tests Filter Topology Setup
open MvPolynomial (X)

variable {P J J' : Type} {Y : Space P} {n m : ℕ} {F : Setup Y} (A : Atlas n F.toFibre) (L : Line F) {Z W : P → ℝ}

structure Expands (Z : P → ℝ) (G : J → List (Term F (m + 1))) (c : J → ℝ)
    (ω : Point n → Jet n) : Prop where
  series : F.Series Z (fun j => poly L.g (G j)) c
  fades (j) : ∀ a ∈ G j, A.TendsToConstantAtEscape Z a.f
  sum : ∀ x ∈ A.points Z, ∃ w : J → _, (∀ j, A.Presents x (G j) (w j)) ∧ A.Sums x (m + 1) (fun j => jet (w j) x) (ω x)

abbrev degree (G : J → List (Term F m)) (T : Sheaves P) := series T fun j => poly L.g (G j)

variable {A L} {G : J → List (Term F (m + 1))} {G' : J' → List (Term F (m + 1))} {c : J → ℝ} {c' : J' → ℝ}

theorem points_mono (le : W ≤ Z) : A.points W ⊆ A.points Z :=
  Set.inter_subset_inter_right _ (closure_mono fun _ ⟨p, a, b⟩ => ⟨p, a.trans_le (le p), b⟩)

theorem escapes_or {U : Ultrafilter P} (u : ∀ᶠ p in U, 0 < Z p) : A.Escapes Z U ∨ ∃ x ∈ A.points Z, A.Converges U x :=
  or_iff_not_imp_right.2 fun no => ⟨u, fun x m h => no ⟨x, h.mem_points m u, h⟩⟩

theorem Expands.add {ω ω'} (h : A.Expands L Z G c ω) (k : A.Expands L Z G' c' ω') : A.Expands L Z (Sum.elim G G') (Sum.elim c c') (ω + ω') := by
  refine ⟨⟨h.1.1, fun _ => poly_mem _ _, Sum.forall.2 ⟨h.1.3, k.1.3⟩, (HasSum.sum (f := Sum.elim c c') h.1.4.hasSum k.1.4.hasSum).summable⟩,
    Sum.forall.2 ⟨h.2, k.2⟩, fun x m => ?_⟩
  obtain ⟨⟨v, a, b⟩, w, c, d⟩ := And.intro (h.3 x m) (k.3 x m)
  exact ⟨Sum.elim v w, Sum.forall.2 ⟨a, c⟩, fun E _ _ Λ K l => by rw [Pi.add_apply, map_add]; exact .sum (b E Λ K l) (d E Λ K l)⟩

variable (A L m) in
theorem exists_localLE : ∃ K ≥ 0, ∀ {J : Type} {Z W} {G : J → List (Term F (m + 1))} {c ω a}, A.Expands L Z G c ω →
    (∀ j, ∀ a ∈ G j, A.Vanishes a.f) → W ≤ Z → 0 ≤ a → (∀ x ∈ A.points W, A.JetLE x (m + 1) (ω x) a) → F.LocalLE W (fun j => poly L.g (G j)) (a * K) := by
  obtain ⟨K, k, r⟩ := A.exists_local m L
  refine ⟨K, k, fun {J Z W G c w a} h v le p small U u => ?_⟩
  rcases escapes_or (A := A) u with u | ⟨x, mem, conv⟩
  · refine ⟨0, ?_, by rw [norm_zero]; positivity⟩
    convert hasSum_zero with j
    refine (cls_poly ..).trans (List.sum_eq_zero (List.forall_mem_map.2 fun a m => ?_))
    have le := le.trans h.1.1
    rw [co_congr (g := 0) (((v j a m U (u.mono le)).filter_mono (near_mono le U)).mono fun p e => by simp [e]), map_zero, zero_mul]
  · obtain ⟨Λ, e, l, -⟩ := r W U x mem.1 conv
    obtain ⟨v, p, s⟩ := h.3 x (points_mono le mem)
    exact ⟨_, by simpa only [e _ _ (p _)] using s _ Λ _ l, l _ _ (small x mem)⟩

variable (A L m) in
theorem exists_norm : ∃ K ≥ 0, ∀ {J : Type} [Countable J] {Z W} {G : J → List (Term F (m + 1))} {c ω a}, A.Expands L Z G c ω →
    (∀ j, ∀ a ∈ G j, A.Vanishes a.f) → F.Concave W → W ≤ Z → 0 ≤ a → (∀ x ∈ A.points W, A.JetLE x (m + 1) (ω x) a) →
    ∀ᶠ T in F.theories, ∀ b χ, T.IsTest (T.LiesOn Z) b χ → T.IsTest (T.LiesOn W) (a * K * b) (degree L G T χ) := by
  obtain ⟨K, k, r⟩ := A.exists_localLE m L
  exact ⟨K * 4 ^ F.C, by positivity, fun h v z le p s => (h.1.norm_le z le (mul_nonneg p k) (r h v le p s)).mono fun T r b χ t => (r b χ t).of_le (by linarith)⟩

end FormsAsCovers.Infinity.Norm.Atlas
