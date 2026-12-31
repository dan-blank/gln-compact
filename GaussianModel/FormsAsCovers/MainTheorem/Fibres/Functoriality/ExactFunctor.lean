import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.ChartNets
import GaussianModel.FormsAsCovers.Period.FibreIndependence

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves NumberField Filter Finset
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True.Finite (on)
open FormsAsCovers.Summit.Exact (Pulls)
open MvPolynomial (supported rename)

variable {P P' Q : Type} {Z u : Q → ℝ} {ρ : P → Q} {ρ' : P' → Q} {T : Sheaves P} {T' : Sheaves P'} {G : T.Ob → T'.Ob} {V : Submodule ℝ (Q → ℝ)} {ζ : Tests.Poly Q}
  {d d' : ℕ} [NeZero d] [NeZero d']

variable (Z ρ ρ' T T' G V) in
structure Commutes : Prop where
  div {u : Q → ℝ} : u ∈ V → u ∘ ρ ∈ T.Div ∧ u ∘ ρ' ∈ T'.Div
  ext {A B C : T.Ob} : T.Ext A B C → T.LiesOn (Z ∘ ρ) A → T.LiesOn (Z ∘ ρ) C → T'.Ext (G A) (G B) (G C)
  twist {u : Q → ℝ} {M : T.Ob} : u ∈ V → T.LiesOn (Z ∘ ρ) M → G (T.twist (u ∘ ρ) M) = T'.twist (u ∘ ρ') (G M)
  liesOn {D : Q → ℝ} {M : T.Ob} : D ∈ V → 0 ≤ D → T.LiesOn (Z ∘ ρ) M → T.LiesOn (D ∘ ρ) M → T'.LiesOn (D ∘ ρ') (G M)

namespace Commutes
variable (h : Commutes Z ρ ρ' T T' G V) (mem : Z ∈ V) (pos : 0 ≤ Z) {χ : T'.Ob → ℝ}
include h mem pos

theorem additive (a : T'.Additive (T'.LiesOn (Z ∘ ρ')) χ) : T.Additive (T.LiesOn (Z ∘ ρ)) (χ ∘ G) :=
  fun _ _ _ e x y z => a (h.ext e x z) (h.liesOn mem pos x x) (h.liesOn mem pos y y) (h.liesOn mem pos z z)

theorem op (m : ζ ∈ supported ℝ V) (a : T'.Additive (T'.LiesOn (Z ∘ ρ')) χ) :
    ∀ M, T.LiesOn (Z ∘ ρ) M → T'.op (ζ.rename (· ∘ ρ')) χ (G M) = T.op (ζ.rename (· ∘ ρ)) (χ ∘ G) M := by
  have q := thick_liesOn (T := T) (Z ∘ ρ)
  induction m using Algebra.adjoin_induction generalizing χ with intro M o
  | algebraMap c => simp
  | add _ _ _ _ x y => simp only [map_add, LinearMap.add_apply, Pi.add_apply, x a M o, y a M o]
  | mul _ _ _ _ x y => rw [map_mul, op_mul, x ((thick_liesOn _).additive_op a _) M o, map_mul (rename _), op_mul]; exact q.op_congr (y a) _ o
  | mem _ m =>
    obtain ⟨u, m, rfl⟩ := m
    have one (χ : T'.Ob → ℝ) M (o : T.LiesOn (Z ∘ ρ) M) : T'.act (1 - T'.shift (-u ∘ ρ')) χ (G M) = T.act (1 - T.shift (-u ∘ ρ)) (χ ∘ G) M := by
      simp [act_shift (neg_mem (h.div m).1), act_shift (neg_mem (h.div m).2), show G (T.twist (-u ∘ ρ) M) = T'.twist (-u ∘ ρ') (G M) from h.twist (neg_mem m) o]
    rw [MvPolynomial.rename_X, MvPolynomial.rename_X, Period.op_X_eq q (h.additive mem pos a) o (le_max_left _ (2 * T'.C)),
      Period.op_X_eq (thick_liesOn _) a (h.liesOn mem pos o o) (le_max_right (2 * T.C) _)]
    clear a
    induction (Polynomial.X * (exists_logPoly (max (2 * T.C) (2 * T'.C))).choose) using Polynomial.induction_on generalizing χ with
    | C c => simp only [Polynomial.aeval_C, AlgHom.commutes]; rfl
    | add _ _ a b => simp only [map_add, LinearMap.add_apply, Pi.add_apply, a, b]
    | monomial n c a =>
      rw [pow_succ, ← mul_assoc]; simp only [map_mul _ _ Polynomial.X, map_mul T'.act, map_mul T.act, Module.End.mul_apply, a, Polynomial.aeval_X]
      exact q.act_congr (one χ) _ o

end Commutes

variable [Divisors Q]

variable (Z) in
structure Formula where
  ι : Type
  [finite : Fintype ι]
  F : ℕ → ι → Q → ℝ
  ζ : ℕ → ι → Tests.Poly Q
  eff : Z ∈ (whole Q).Div ∧ 0 ≤ Z
  div (l x) : F l x ∈ (whole Q).Div ∧ 0 ≤ F l x
  mem (l x) : ζ l x ∈ supported ℝ (whole Q).Div
  cover (l) : ∃ c ≥ 0, ∀ p, 0 < Z p → ∃ x, Z p ≤ c * F l x p

variable (ρ T) in
def Formula.Gives (Φ : Formula Z) (χ t : T.Ob → ℝ) : Prop := ∃ s : ℕ → T.Ob → ℝ, (∀ l, T.Additive (T.LiesOn (Z ∘ ρ)) (s l)) ∧ ∀ M, T.LiesOn (Z ∘ ρ) M →
  HasSum (s · M) (t M) ∧ ∀ l x, T.LiesOn (Φ.F l x ∘ ρ) M → s l M = T.op ((Φ.ζ l x).rename (· ∘ ρ)) χ M

instance : CountableInterFilter (spaces Q) := by unfold spaces; infer_instance

theorem spaces_mem (m : u ∈ (whole Q).Div) : ∀ᶠ V in spaces Q, u ∈ V := CountableGenerateSets.basic (Set.mem_image_of_mem (fun u => {V : Submodule ℝ (Q → ℝ) | u ∈ V}) m)

theorem spaces_supported (m : ζ ∈ supported ℝ (whole Q).Div) : ∀ᶠ V : Submodule ℝ _ in spaces Q, ζ ∈ supported ℝ V :=
  ((eventually_all_finset _).2 fun _ k => spaces_mem (MvPolynomial.mem_supported.1 m k)).mono fun _ => MvPolynomial.mem_supported.2

theorem tendsto_spaces {ι : Type*} {l : Filter ι} [CountableInterFilter l] {V : ι → Submodule ℝ (Q → ℝ)} (h : ∀ u ∈ (whole Q).Div, ∀ᶠ i in l, u ∈ V i) : Tendsto V l (spaces Q) :=
  le_countableGenerate_iff_of_countableInterFilter.2 (Set.image_subset_iff.2 h)

theorem Formula.comp (Φ : Formula Z) : ∀ᶠ V in spaces Q, ∀ {P P' : Type} {ρ : P → Q} {ρ' : P' → Q} {T T' G χ t}, Commutes Z ρ ρ' T T' G V →
    T'.Additive (T'.LiesOn (Z ∘ ρ')) χ → Φ.Gives ρ' T' χ t → Φ.Gives ρ T (χ ∘ G) (t ∘ G) := by
  have := Φ.finite
  filter_upwards [spaces_mem Φ.eff.1, eventually_countable_forall.2 fun l => eventually_all.2 fun x => (spaces_mem (Φ.div l x).1).and (spaces_supported (Φ.mem l x))]
    with V z m _ _ ρ ρ' T T' G χ t h add ⟨s, a, k⟩
  refine ⟨(s · ∘ G), fun l => h.additive z Φ.eff.2 (a l), fun M o => (k _ (h.liesOn z Φ.eff.2 o o)).imp_right fun e l x y => ?_⟩
  exact (e l x (h.liesOn (m l x).1 (Φ.div l x).2 o y)).trans (h.op z Φ.eff.2 (m l x).2 add M o)

variable [Divisors P] [Divisors P']

theorem div_comp (h : Pulls ρ) (d : u ∈ (whole Q).Div) : u ∘ ρ ∈ (whole P).Div := let ⟨_, a, b⟩ := mem_span_cone.1 d; mem_span_cone.2 ⟨_, h a, h b⟩

theorem Formula.unique (Φ : Formula Z) (h : Pulls ρ) : ∀ᶠ T in (whole P).rich, ∀ ⦃χ χ' t t'⦄, Φ.Gives ρ T χ t → Φ.Gives ρ T χ' t' →
    (∀ M, T.LiesOn (Z ∘ ρ) M → χ M = χ' M) → ∀ M, T.LiesOn (Z ∘ ρ) M → t M = t' M := by
  have := Φ.finite
  choose c pos le using Φ.cover
  filter_upwards [eventually_countable_forall.2 fun l => eventually_cover _ (div_comp h Φ.eff.1) (fun x => div_comp h (Φ.div l x).1) _ (fun p => le l (ρ p)) (pos l)]
    with T cover χ χ' t t' ⟨s, a, k⟩ ⟨s', a', k'⟩ e M o
  refine (k M o).1.unique ((k' M o).1.congr_fun fun l => sub_eq_zero.1 (cover l _ ((a l).sub (a' l)) (fun x N m => sub_eq_zero.2 ?_) M o))
  have o := m.mono fun _ _ => inf_le_left
  have y := m.mono fun _ _ => inf_le_right
  rw [(k N o).2 l x y, (k' N o).2 l x y, (thick_liesOn _).op_congr e _ o]

theorem rename_mem {σ τ : Type} {s : Set σ} {t : Set τ} {ζ : MvPolynomial σ ℝ} {g} (m : ζ ∈ supported ℝ s) (h : s.MapsTo g t) : ζ.rename g ∈ supported ℝ t :=
  MvPolynomial.mem_supported.2 fun _ k => let ⟨_, a, e⟩ := MvPolynomial.mem_vars_rename _ _ k; e ▸ h (MvPolynomial.mem_supported.1 m a)

theorem rename_congr {σ τ : Type} {s : Set σ} {ζ : MvPolynomial σ ℝ} {g g' : σ → τ} (m : ζ ∈ supported ℝ s) (h : s.EqOn g g') : ζ.rename g = ζ.rename g' :=
  AlgHom.adjoin_le_equalizer (rename g) (rename g') (Set.forall_mem_image.2 fun _ k => by simp [h k]) m

theorem inner_whole_op {Ω : Set Q} (m : ζ ∈ supported ℝ (whole Q).Div) : ∀ᶠ I in inner Ω Z d, ∀ ⦃χ⦄, I.S.Additive (I.S.LiesOn Z) χ →
    ∀ M, I.S.op ζ χ (I.ι M) = I.T.op (ζ.rename (on Ω)) (χ ∘ I.ι) M :=
  have d {u} (k : u ∈ ζ.vars) := MvPolynomial.mem_supported.1 m k
  ((eventually_all_finset _).2 fun _ k => (inner_mem (d k)).and (eventually_inner_of_rich (eventually_div (on_div (d k))))).mono fun I k _ a =>
    congrFun (I.inside.op (MvPolynomial.mem_supported.2 k) a)

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n] {pr : Q → Pair n} {f : Lattices n N → ℝ} {σ : ℝ}

end FormsAsCovers.Summit.Fibres
