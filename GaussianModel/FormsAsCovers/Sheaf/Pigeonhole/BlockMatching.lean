import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.CodeWordMatching

noncomputable section

namespace FormsAsCovers.Sheaf.Pigeon

open GaussianFoundations GaussianFoundations.Laurent Maass Lin.Sub Grand Grand.Transport Finset
open Grand.Variety (Consts excess IsGeneric Ray)
open scoped Polynomial Pointwise

variable {K F β : Type} [OpField K] [OpField F] [Consts K F] [Fintype β] {N V W : Set F} {n z D D' e : ℕ} {μ δ ε : ℝ}

theorem finite_prod {l : List (Set F)} (h : ∀ V ∈ l, V.Finite) : l.prod.Finite := List.prod_induction _ (fun _ _ => .mul) Set.finite_one h

variable (K F) in
structure Points where
  Ω : Type
  Ω' : Type
  [field : OpField Ω]
  [field' : OpField Ω']
  [algebra : Algebra ℚ Ω]
  j : K →ₒ Ω
  p : ℕ → F →ₒ Ω
  generic : IsGeneric j p
  i : Ω →ₒ Ω'
  ρ : F →ₒ Ω'

namespace Points
attribute [instance] field field' algebra
variable (P : Points K F)

instance : CharZero (Op (lin P.Ω)) := charZero_of_injective_ringHom ((toOp P.Ω).toRingHom.comp (algebraMap ℚ _)).injective

inductive Comb (W : Set F) : (ℕ → P.Ω) → P.Ω' → Prop
  | zero : Comb W 0 0
  | add {x y x' y'} : Comb W x y → Comb W x' y' → Comb W (x + x') (y + y')
  | term {t} (a) : t ∈ W → Comb W (P.p · t * a) (P.ρ t * P.i a)

variable (β) in
structure Sharp (W : Set F) (n : ℕ) (ε : ℝ) : Prop where
  lower {x y} : P.Comb W x y → (1 - ε / 2) * n ≤ ∑ v : Fin n, ‖x v‖ → 1 - ε ≤ ‖y‖
  upper {x : Bool → β → ℕ → P.Ω} {y : Bool → β → P.Ω'} : (∀ b i, P.Comb W (x b i) (y b i)) → (∀ v < n, QuaternionForms.Mx.rk (.of (x · · v)) ≤ 1) → QuaternionForms.Mx.rk (.of y) ≤ 1 + ε

theorem rankAt_eq (f : V.Finite) (B : Finset (Fin n)) :
    rankAt (fun f (k : Fin n) => toOp P.Ω (P.p k f)) V B = Variety.rankAt P.p (B.map Fin.valEmbedding) V := by
  have : (consts (lin P.Ω) (Fin n)).map (.pull (Subtype.val : B → _)) = consts _ _ := by ext; simp [consts]
  rw [rankAt, map_spread, this, ← toReal_Rk_mod, consts, mod_spread f, Variety.rankAt, Variety.values,
    ← QuaternionForms.Rk.map_eq (LinearMap.funLeft_injective_of_surjective P.Ωᵐᵒᵖ P.Ω _ (B.equivMap Fin.valEmbedding).surjective)]
  simp only [Submodule.map_span, Set.image_image, Submodule.map_bot, ofOp_toOp]; rfl

theorem even (n) : Even K fun v : Fin n => ((toOp P.Ω).comp (P.p v)).toRingHom where
  apart v w := fun ⟨T, a, b⟩ => ⟨T, ((toOp P.Ω).comp (P.p v)).lies_iff.2 a, ((toOp P.Ω).comp (P.p w)).lies_iff.2 b⟩
  even f e := (P.rankAt_eq f _).trans ((P.generic.even f (by simpa)).trans (P.rankAt_eq f _).symm)
  rich f n l := by
    have := P.generic.le (n.map (f := Fin.valEmbedding)) f l
    rwa [← P.rankAt_eq f, card_map, add_mul, inv_mul_eq_div, inv_mul_eq_div] at this

variable {P}

theorem Comb.sum {α : Type} (s : Finset α) {x : α → ℕ → P.Ω} {y : α → P.Ω'} (h : ∀ a, P.Comb W (x a) (y a)) : P.Comb W (fun v => ∑ a ∈ s, x a v) (∑ a ∈ s, y a) := by
  classical
  induction s using Finset.induction with
  | empty => exact .zero
  | insert a s n ih => simp only [sum_insert n]; exact (h a).add ih

theorem Comb.mul {S : Set Site} {x y s l} (h : P.Comb W x y) (m : s ∈ N) (o : ∀ t ∈ W, Lies S t) (k : Lies Sᶜ l) :
    P.Comb (N * W) (fun v => P.p v s * l * x v) (P.ρ s * P.i l * y) := by
  induction h with
  | zero => simpa using! .zero
  | add _ _ a b => simpa [mul_add] using! a.add b
  | @term t a w =>
    have p v := (Lies.apart ((P.p v).lies_iff.2 (o t w)) k disjoint_compl_right).commute.left_comm a
    have q := (Lies.apart (P.ρ.lies_iff.2 (o t w)) (P.i.lies_iff.2 k) disjoint_compl_right).commute.left_comm (P.i a)
    simpa [mul_assoc, p, q] using Comb.term (P := P) (l * a) (Set.mul_mem_mul m w)

theorem Comb.eval {S : Set Site} {x y l} {d : F[X]} (h : P.Comb W x y) (m : ∀ k, d.coeff k ∈ N) (o : ∀ t ∈ W, Lies S t) (k : Lies Sᶜ l) :
    P.Comb (N * W) (fun v => (d.map (P.p v).toRingHom).eval l * x v) ((d.map P.ρ.toRingHom).eval (P.i l) * y) := by
  simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, sum_mul, ← map_pow P.i]
  exact .sum _ fun a => h.mul (m a) o (pow_mem (S := lying P.Ω Sᶜ) k a)

end Points
end FormsAsCovers.Sheaf.Pigeon
