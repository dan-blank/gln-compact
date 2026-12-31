import GaussianModel.FormsAsCovers.SheafTests.NullPolynomials
import GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.Restrictions

namespace FormsAsCovers.Near
open Filter Tests Tests.Sheaves Tests.Space
open MvPolynomial (X)
variable {P : Type} {Y : Space P} {B S R D D' τ z : P → ℝ}

theorem eventually_liesOn (b : B ∈ Y.Div) (d : D ∈ Y.Div) (c : ℝ) (hc : 0 ≤ c) (l : ∀ p, 0 < B p → 0 < D p → min (B p) (D p) ≤ c * S p) :
    ∀ᶠ T in Y.rich, ∀ M, T.LiesOn B M → T.LiesOn D M → T.LiesOn S M :=
  (eventually_inf b d).mono fun _ h M m n => (h M m n).of_le c fun p q => l p (lt_inf_iff.1 q).1 (lt_inf_iff.1 q).2

theorem res_eq_of_zero {T : Sheaves P} {Q : T.Ob → Prop} {t M} (q : T.IsThick Q) (e : T.Eff D) (e' : T.Eff D') (s : D ⊔ D' ∈ T.Div)
    (add : T.Additive (fun N => Q N ∧ T.LiesOn (D ⊔ D') N) t) (zero : ∀ N, Q N → T.LiesOn |D - D'| N → t N = 0) (m : Q M) :
    T.res D t M = T.res D' t M := by
  have key {A} (a : T.Eff A) (l : A ≤ D ⊔ D') (k : D ⊓ D' ≤ A) : T.res (D ⊔ D') t M = T.res A t M := by
    have f : T.Eff (D ⊔ D' - A) := ⟨sub_mem s a.1, sub_nonneg.2 l⟩
    have := q.res_add a f (t := t) (by simpa using add) m
    rw [q.res_congr f (s := 0) (fun N n h => zero N n (h.mono fun p _ =>
      ((sub_le_sub_left k _).trans ((sup_sub_inf_eq_abs_sub D D').trans (abs_sub_comm ..)).le) p)) m] at this
    simpa using this
  rw [← key e le_sup_left inf_le_left, key e' le_sup_right inf_le_right]

structure IsNode (Y : Space P) (B τ z S R : P → ℝ) : Prop where
  near : B ∈ Y.Div
  far : τ ∈ Y.Div ∧ 0 ≤ τ
  leg : z ∈ Y.Div ∧ 0 ≤ z
  fibre : S ∈ Y.Div ∧ 0 ≤ S
  rest : R ∈ Y.Div ∧ 0 ≤ R
  disjoint (p) : S p = 0 ∨ R p = 0
  meet : ∃ c ≥ 0, ∀ p, min (B p) (τ p) ≤ c * (S p + R p) ∧ min (B p) (z p) ≤ c * S p
  deep : ∃ c ≥ 0, ∀ p, 0 < S p → c * S p < B p → τ p = z p
  flat : Y.FlatOn {p | 0 < (B ⊓ S) p} (τ - z)

end FormsAsCovers.Near
