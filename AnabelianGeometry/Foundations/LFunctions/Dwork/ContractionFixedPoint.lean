import AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.ToricCharacterSums
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.DworkTheory
theorem exists_approx_fixedPoint_of_cauchy_contractions {R α : Type} [CommRing R] (π : R) [IsAdicComplete (Ideal.span {π}) R]
    (G : ℕ → (α → R) → α → R)
    (hG : ∀ h c x y, (∀ a, π ^ c ∣ x a - y a) → ∀ a, π ^ (c + 1) ∣ G h x a - G h y a)
    (hC : ∀ c, ∃ H, ∀ h, H ≤ h → ∀ x a, π ^ c ∣ G h x a - G H x a) :
    ∃ M : α → R, ∀ c, ∃ H, ∀ h, H ≤ h → ∀ a, π ^ c ∣ M a - G h M a := by
  choose H hH using hC
  have hH2 : ∀ c x a, π ^ c ∣ G (H (c + 1)) x a - G (H c) x a := by
    intro c x a
    have h1 := hH c (max (H c) (H (c + 1))) (le_max_left _ _) x a
    have h2 := (pow_dvd_pow π (Nat.le_succ c)).trans (hH (c + 1) (max (H c) (H (c + 1))) (le_max_right _ _) x a)
    have := dvd_sub h1 h2
    simpa using this
  let x : ℕ → α → R := fun n => Nat.rec (fun _ => 0) (fun c y => G (H (c + 1)) y) n
  have hx : ∀ c, x (c + 1) = G (H (c + 1)) (x c) := fun _ => rfl
  have hs : ∀ c a, π ^ c ∣ x (c + 1) a - x c a := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      intro a
      have := dvd_add (hG (H (c + 2)) c _ _ ih a) (hH2 (c + 1) (x c) a)
      rw [hx (c + 1)]
      nth_rewrite 2 [hx c]
      simpa using this
  have key : ∀ (c : ℕ) (u v : R), u ≡ v [SMOD (Ideal.span {π} ^ c • ⊤ : Submodule R R)] ↔ π ^ c ∣ u - v := by
    intro c u v
    rw [SModEq.sub_mem, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]
  have hl : ∀ a, ∃ L, ∀ c, π ^ c ∣ x c a - L := by
    intro a
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := Ideal.span {π}) (M := R) inferInstance (f := fun n => x n a) (by
      intro m n hmn
      rw [key]
      induction n, hmn using Nat.le_induction with
      | base => simp
      | succ n hmn ih =>
        have := dvd_sub ih ((pow_dvd_pow π hmn).trans (hs n a))
        have e : x m a - x n a - (x (n + 1) a - x n a) = x m a - x (n + 1) a := by ring
        rwa [e] at this)
    exact ⟨L, fun c => (key _ _ _).1 (hL c)⟩
  choose M hM using hl
  refine ⟨M, fun c => ⟨H (c + 1), fun h hh a => ?_⟩⟩
  refine (pow_dvd_pow π (Nat.le_succ c)).trans ?_
  have h1 := hG h c _ _ (fun a => hM a c) a
  have h2 := hH (c + 1) h hh (x c) a
  have h3 := hM a (c + 1)
  rw [hx] at h3
  have := dvd_sub (dvd_sub h1 h2) h3
  convert this using 1
  ring
theorem eq_zero_of_forall_pow_dvd_of_isAdicComplete {R : Type} [CommRing R] (π : R) [IsAdicComplete (Ideal.span {π}) R] (x : R)
    (h : ∀ c, π ^ c ∣ x) : x = 0 := by
  refine IsHausdorff.haus (I := Ideal.span {π}) (M := R) inferInstance x fun c => ?_
  rw [SModEq.sub_mem, Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]
  simpa using h c
theorem pow_dvd_map_of_fixed {R : Type} [CommRing R] {π : R} {si : R ≃+* R} (h : si π = π) {c : ℕ} {x : R} (hx : π ^ c ∣ x) :
    π ^ c ∣ si x := by
  have := map_dvd si hx
  rwa [map_pow, h] at this
end PadicSections.G.FunctionFieldLanglands.DworkTheory
