import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.PiecewisePolynomials
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.ChartCycle

noncomputable section
namespace FormsAsCovers.Summit.Hecke
open FormsAsCovers.Tests Space Sheaves Filter Finset Fibres
open Grand.Limit (Divisors units)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True.Finite (on)
open MvPolynomial (X)
variable {P ι : Type} {T : Sheaves P} {Z D u : P → ℝ} {χ χ' t : T.Ob → ℝ} {a b r R : ℝ}

theorem exists_norm_op (ζ : Tests.Poly P) (C : ℕ) (R : (P → ℝ) → ℝ) : ∃ E, ∀ T : Sheaves P, T.C = C → (∀ u ∈ T.Div, T.Dom (R u) u) →
    T.NormLE (MvPolynomial.aeval T.log ζ) E := by
  induction ζ using MvPolynomial.induction_on with
  | C c => exact ⟨_, fun _ _ _ => by rw [MvPolynomial.aeval_C]; exact normLE_const c⟩
  | add _ _ a b => exact ⟨_, fun T e d => by rw [map_add]; exact (a.choose_spec T e d).add (b.choose_spec T e d)⟩
  | mul_X _ u a =>
    obtain ⟨n, p⟩ := price_exists_degreeNormBound_eq_pow C
    refine ⟨a.choose * (2 * max (R u) 1) ^ n, fun T e d => ?_⟩
    rw [map_mul, MvPolynomial.aeval_X]
    refine (a.choose_spec T e d).mul ?_
    by_cases m : u ∈ T.Div
    · exact p T e _ ▸ (normLE_todd_log (le_max_right ..) ((d u m).mono (le_max_left ..))).2
    · simpa [log, shift, m] using (normLE_const (T := T) 0).mono (b := (2 * max (R u) 1) ^ n) (by rw [abs_zero]; positivity)

variable [Divisors P] {Ω : Set P}

variable (Z) in
structure Class where
  κ : Type
  [finite : Fintype κ]
  F : κ → P → ℝ
  ζ : κ → Tests.Poly P
  div (x) : F x ∈ (whole P).Div
  cover (p) : 0 < Z p → ∃ x, Z p ≤ F x p

attribute [instance] Class.finite

namespace Class
variable (c c' : Class Z)

def Gives (T : Sheaves P) (χ t : T.Ob → ℝ) : Prop := T.Additive (T.LiesOn Z) t ∧ ∀ x M, T.LiesOn (Z ⊓ c.F x) M → t M = T.op (c.ζ x) χ M

def mul : Class Z := ⟨c.κ × c'.κ, fun x => c.F x.1 ⊓ c'.F x.2, fun x => c.ζ x.1 * c'.ζ x.2, fun _ => inf_div (c.div _) (c'.div _),
  fun p q => let ⟨x, a⟩ := c.cover p q; let ⟨y, b⟩ := c'.cover p q; ⟨(x, y), le_inf a b⟩⟩

variable {c c'} in
theorem Gives.mul (h : c.Gives T χ' t) (k : c'.Gives T χ χ') : (c.mul c').Gives T χ t := ⟨h.1, fun x M m =>
  (h.2 x.1 M ((Within.of_le inf_le_left).liesOn M m)).trans <|
    ((thick_liesOn _).op_congr (k.2 x.2) _ ((Within.of_le inf_le_right).liesOn M m)).trans (congrFun op_mul.symm M)⟩

variable {c} in
theorem Gives.op (g : c.Gives T χ t) (ζ) : c.Gives T (T.op ζ χ) (T.op ζ t) := ⟨(thick_liesOn Z).additive_op g.1 ζ, fun x M m => by
  rw [(thick_liesOn _).op_congr (g.2 x) ζ m, ← op_mul, mul_comm, op_mul]⟩

theorem unique (dZ : Z ∈ (whole P).Div) : ∀ᶠ T in (whole P).rich, ∀ ⦃χ t t'⦄, c.Gives T χ t → c.Gives T χ t' → ∀ M, T.LiesOn Z M → t M = t' M :=
  (Space.eventually_cover c.F dZ c.div 1 (by simpa using c.cover)).mono fun _ k _ _ _ g g' M m =>
    sub_eq_zero.1 (k _ (g.1.sub g'.1) (fun x N m => sub_eq_zero.2 ((g.2 x N m).trans (g'.2 x N m).symm)) M m)

theorem isTest (node : IsNode Ω Z) : ∀ᶠ T in (whole P).rich, ∀ ⦃E a χ t⦄, 0 ≤ E → (∀ x, T.NormLE (MvPolynomial.aeval T.log (c.ζ x)) E) →
    T.IsTest (T.LiesOn Z) a χ → c.Gives T χ t → T.IsTest (T.LiesOn Z) (E * a * T.cost 1 ^ 2) t := by
  refine (eventually_isTest c.F c.div node.div node.nonneg ?_ 1 (by simpa using c.cover) le_rfl).mono fun T cut E a χ t p n h g =>
    cut t _ (mul_nonneg p h.2) g.1 fun x N m => g.2 x N m ▸ (n x (thick_liesOn Z) h).le (on_left N m)
  obtain ⟨u, a, v, b, rfl⟩ := node.out
  exact ⟨_, (whole P).sup_mem (unit_convex (neg_mem a)) (unit_convex (neg_mem b)), fun p q => by dsimp at q ⊢; clear a b node c; grind⟩

end Class

variable {d : ℕ} [NeZero d]

theorem inner_liesOn (h : D ∈ (whole P).Div) : ∀ᶠ I in inner Ω Z d, ∀ M, I.T.LiesOn (on Ω D) M ↔ I.S.LiesOn D (I.ι M) :=
  (inner_mem (sup_div h (zero_mem _))).mono fun I m M => by
    rw [← liesOn_sup_zero, ← liesOn_sup_zero (D := D)]; exact I.inside.liesOn m le_sup_right

theorem exists_class (node : IsNode Ω Z) {t : Rule Ω} (h : t ∈ piecewise (Global.space Ω) (on Ω Z) (on Ω Z)) :
    ∃ c : Class Z, ∀ᶠ I in inner Ω Z d, ∀ ⦃a χ⦄, I.S.IsTest (I.S.LiesOn Z) a χ → c.Gives I.S χ (I.extend (t I.T (χ ∘ I.ι))) := by
  obtain ⟨add, κ, _, F, ζ, dF, z, cov⟩ := h
  refine ⟨⟨κ, (up <| F ·), (ζ · |>.rename up), fun _ => up_div _, fun p q => (cov ⟨p, node.mem p q⟩ (by simpa)).imp fun x l => ?_⟩, ?_⟩
  · rwa [inf_idem, ← on_up (dF x).1] at l
  filter_upwards [eventually_inner_of_rich (mem_adds.1 add), eventually_all.2 fun x => eventually_inner_of_rich (mem_zero.1 (z x)), eventually_all.2 fun x => inner_op (dF x).2,
    eventually_all.2 fun x => inner_liesOn (inf_div node.div (up_div (F x)))] with I add z op lies a χ t
  have t' := I.isTest_iff.2 t
  refine ⟨I.additive_iff.1 (by simpa using add _ _ t'), fun x M m => I.forall_iff (p := fun M => I.S.LiesOn _ M → _ = I.S.op _ χ M).2 (fun M m => ?_) M (on_left M m) m⟩
  rw [← lies, show on Ω (Z ⊓ up (F x)) = on Ω Z ⊓ on Ω (up (F x)) from rfl, on_up (dF x).1] at m
  exact (I.extend_apply ..).trans ((sub_eq_zero.1 (z x _ _ t' M m)).trans (congrFun (op x t.1) M).symm)

end FormsAsCovers.Summit.Hecke
