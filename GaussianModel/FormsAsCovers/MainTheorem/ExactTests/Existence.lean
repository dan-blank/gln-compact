import GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Main
import GaussianModel.FormsAsCovers.MainTheorem.ExactTests.ThickComplexes
import GaussianModel.FormsAsCovers.MainTheorem.Model.ThickAlongDivisor

noncomputable section

namespace FormsAsCovers.Summit.Exact

open FormsAsCovers.Tests Sheaves Filter FormsAsCovers.Near
open FormsAsCovers.Infinity.True (Layered HasNormsOnClassAndDivisor)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)
open FormsAsCovers.Near.Copy (whole)

variable {P Q : Type} {κ κ' : TheoryConstantsCost} {T : Sheaves P} {C : ℕ}

instance : Preorder TheoryConstantsCost := .lift fun κ => (κ.C, κ.K, κ.layers)

instance : IsDirectedOrder TheoryConstantsCost := ⟨fun a b => ⟨⟨a.C ⊔ b.C, a.K ⊔ b.K, a.layers ⊔ b.layers, le_sup_of_le_left a.one_le, fun n => lt_sup_of_lt_left (a.pos n)⟩,
  ⟨le_sup_left, le_sup_left, le_sup_left⟩, le_sup_right, le_sup_right, le_sup_right⟩⟩

theorem built_raise {S a b M} (h : T.Built S a M) (l : a ≤ b) : Objects.Built { T.T with C } S b M := by
  induction h generalizing b with
  | zero z k => exact .zero z (k.trans l)
  | of q k => exact .of q (k.trans l)
  | ext t _ _ k x y => exact .ext t (x le_rfl) (y le_rfl) (k.trans l)

theorem mul_mass_le_pow_mul_mass_for_cost (l : T.C ≤ C) {R : ℝ} (one : 1 ≤ R) {M} : T.cost R * T.mass M ≤ (2 * R) ^ C * T.mass M :=
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) l) (T.mass_nonneg M)

abbrev raise (T : Sheaves P) (l : T.C ≤ C) : Sheaves P :=
  ⟨{ T.T with C }, T.one_le.trans l, T.nef, T.absorbs, T.rotate, T.mass_nonneg, T.mass_ext, T.ext_zero, T.kills_zero, T.kills_mono, T.kills_ext, T.kills_inf, T.twist_zero,
    T.twist_add, T.ext_twist, T.kills_twist, fun h M => (T.koszul h M).imp fun N ⟨e, z, t⟩ => ⟨e, Nat.le_induction (P := fun k _ => T.mass (N k) = 0) z (fun k _ z =>
      have q := T.thick_liesOn 0
      (q.ext₃ (t k) (q.twist _ (q.zero z)) (q.zero z)).mass_eq le_rfl) C l, t⟩,
    fun one a b e => (T.mass_twist one a b e).trans (mul_mass_le_pow_mul_mass_for_cost l one), T.ext_cone, T.kills_cone, T.cone_add, T.cone_twist, T.cone_comm, T.cone_ext,
    fun one z m d k => built_raise (T.cut one z m d k) (mul_mass_le_pow_mul_mass_for_cost l one), fun a b k => built_raise (T.layers a b k) (mul_mass_le_pow_mul_mass_for_cost l le_rfl), T.glue⟩

theorem isTest_raise {l : T.C ≤ C} {S c χ} : (raise T l).IsTest S c χ ↔ T.IsTest S c χ := ⟨fun t => ⟨t.1, t.2, t.3⟩, fun t => ⟨t.1, t.2, t.3⟩⟩

theorem op_raise (l : T.C ≤ C) {c χ} (t : T.IsTest (fun _ => True) c χ) (θ M) : (raise T l).op θ χ M = T.op θ χ M := by
  have one u : Ideal.Quotient.mkₐ ℝ T.triv ((raise T l).log u) = Ideal.Quotient.mkₐ ℝ T.triv (T.log u) := by
    have z : Ideal.Quotient.mkₐ ℝ T.triv (1 - T.shift (-u)) ^ (2 * T.C) = 0 := by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 (pow_mem_triv _)
    change Ideal.Quotient.mkₐ ℝ T.triv ((1 - T.shift (-u)) * Polynomial.aeval (1 - T.shift (-u)) (exists_logPoly (2 * C)).choose) = _
    simp only [Sheaves.log, todd, map_mul, ← Polynomial.aeval_algHom_apply]
    exact neg_injective (((exists_logPoly _).choose_spec _ _ (pow_eq_zero_of_le (by omega) z)).symm.trans ((exists_logPoly _).choose_spec _ _ z))
  have all : MvPolynomial.aeval (S₁ := T.Ring) (raise T l).log θ - MvPolynomial.aeval T.log θ ∈ T.triv := Ideal.Quotient.eq.1 <|
    (MvPolynomial.comp_aeval_apply _ (Ideal.Quotient.mkₐ ℝ T.triv) θ).trans <|
      (congrArg (MvPolynomial.aeval · θ) (funext one)).trans (MvPolynomial.comp_aeval_apply _ (Ideal.Quotient.mkₐ ℝ T.triv) θ).symm
  have := IsThick.act_triv (T := T) thick_top all t.1 (M := M) trivial
  rw [map_sub] at this
  exact sub_eq_zero.1 this

theorem layered_raise (h : Layered T κ.K κ.layers) (le : κ ≤ κ') (l : T.C ≤ C) : Layered (raise T l) κ'.K κ'.layers := by
  have K : κ.K ≤ κ'.K := le.2.1
  have more {M} := mul_le_mul_of_nonneg_right K (T.mass_nonneg M)
  have dom {u} (d : T.Dom κ'.K⁻¹ u) := d.mono (inv_anti₀ (one_pos.trans_le κ.one_le) K)
  have kills {u N} (p : 0 ≤ u) (k : T.Kills (κ.K • u) N) : T.Kills (κ'.K • u) N := T.kills_mono k fun _ _ => mul_le_mul_of_nonneg_right K (p _)
  refine ⟨fun a b k => built_raise (h.thin a b k) more, fun {z A G M R} n nef p below two concavity a b c on => ?_⟩
  have L : κ.layers n ≤ κ'.layers n := le.2.2 n
  have := T.mass_nonneg M; have := T.mass_nonneg (T.cone (A ⊔ 0) M)
  have one := one_le_two.trans two
  obtain ⟨B, k, near⟩ := h.flat n nef p below two concavity (Objects.Dom.mono (T := T) a (inv_anti₀ (κ.pos n) L)) b c on
  refine ⟨B, ⟨fun p l d => (k.piece p l (dom d)).imp_right (.imp (kills p) (·.trans more)),
    fun p q e a b ⟨x, y, u, v⟩ => (k.split p q e (dom a) (dom b) ⟨x, y, u, v⟩).trans ?_, fun p q e a b ⟨x, y, u, v⟩ => (k.swap p q e (dom a) (dom b)
      ⟨x, y, fun m => u ⟨m.1, kills p m.2.1, kills q m.2.2⟩, fun m => v ⟨m.1, kills p m.2.1, kills q m.2.2⟩⟩).trans ?_⟩, fun φ a ⟨x, y, u, v⟩ => (near φ a ⟨x, y, u, v⟩).trans ?_⟩
  all_goals obtain ⟨_, _⟩ := y; dsimp only; gcongr

theorem Fit.le (f : Fit κ T) (le : κ ≤ κ') : T.C ≤ κ'.C := f.rules.const.trans_le le.1

theorem Fit.raise (f : Fit κ T) (le : κ ≤ κ') : Fit κ' (raise T (f.le le)) := by
  have K : κ.K ≤ κ'.K := le.2.1
  have r := f.rules
  have more {a M} (p : 0 ≤ a) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right K p) (T.mass_nonneg M)
  refine ⟨⟨rfl, κ'.one_le, fun a b h => (r.segre a b fun n l => h n (l.trans K)).trans
      (mul_le_mul_of_nonneg_right K ((T.mass_nonneg _).trans (h 0 (by simpa using zero_le_one.trans κ'.one_le)))), r.summand,
    fun p d k => built_raise (r.cut p d k) (mul_le_mul_of_nonneg_right K (T.mass_nonneg _)), fun p d n a t x y => (r.even p d n a t x y).trans (more a)⟩,
    fun e => ⟨(f.thick e).1, fun A M t c a x y on test p cover => ((f.thick e).2 x y on ⟨test.1, test.2, test.3⟩ p cover).trans (more p)⟩, layered_raise f.layered le _,
    fun G Z t M a b k n concavity p d pk pn pb test off on => (f.quiet concavity p d pk pn pb ⟨test.1, test.2, test.3⟩ off on).trans (mul_le_mul_of_nonneg_right K ?_),
    fun a b c d => have q := f.sub a b c d; ⟨⟨q.1.1, q.1.2, q.1.3, q.1.4⟩, q.cone, fun s one z m d k => built_raise (q.cut s one z m d k) (mul_mass_le_pow_mul_mass_for_cost (f.le le) one),
      fun s a b k => built_raise (q.layers s a b k) (mul_mass_le_pow_mul_mass_for_cost (f.le le) le_rfl), q.glue⟩,
    fun Z t M a b k n p d pk pn pb test off on => (f.calm p d pk pn pb ⟨test.1, test.2, test.3⟩ off on).trans (mul_le_mul_of_nonneg_right K ?_)⟩
  all_goals have := T.mass_nonneg M; have := T.mass_nonneg (T.cone ((k : ℝ)⁻¹ • Z) M); have := test.nonneg; positivity

variable [Divisors P] [Divisors Q] {ζ : Class P} {V : P → ℝ} {H Z : P × ℝ → ℝ} {m : ℕ} {B : ℝ}

theorem Class.IsExact.lower (h : ζ.IsExact V H Z κ' m B) (le : κ ≤ κ') : ζ.IsExact V H Z κ m B := fun Y _ σ p => by
  obtain ⟨s, sub, count, k⟩ := Space.exists_countable_of_eventually_rich (h Y σ p)
  filter_upwards [(eventually_countable_ball count).2 fun _ m => Space.eventually_nef (sub m)] with T rich f R a b N c d
  exact Eventually.mono (k (raise T (f.le le)) rich (f.raise le) R a b N c d) fun j n _ χ t M q => op_raise (f.le le) t _ M ▸ n (isTest_raise.2 t) q

theorem Class.IsThin.lower (h : ζ.IsThin V H Z κ') (le : κ ≤ κ') : ζ.IsThin V H Z κ := fun δ a R b ε c => by
  obtain ⟨A, pos, B, N₀, h⟩ := h δ a R b ε c
  refine ⟨A, pos, B, N₀, fun Y _ σ p => ?_⟩
  obtain ⟨s, sub, count, k⟩ := Space.exists_countable_of_eventually_rich (h Y σ p)
  filter_upwards [(eventually_countable_ball count).2 fun _ m => Space.eventually_nef (sub m)] with T rich f N a b c
  exact (k (raise T (f.le le)) rich (f.raise le) N a b c).mono fun j n χ t M q => op_raise (f.le le) t _ M ▸ n χ (isTest_raise.2 t) M q

variable {d : ℕ} [NeZero d] {X : Model Q d} {L : (convex Q).Convex} {u : Q → ℝ} {σ : Q → P × ℝ} {δ R N : ℝ}

variable (Q) in
def polarisations : Filter (convex Q).Convex := .countableGenerate ((fun u => {L | u ∈ Deg L}) '' {u | IsConvex u})

instance : CountableInterFilter (polarisations Q) := inferInstanceAs (CountableInterFilter (.countableGenerate _))

theorem eventually_deg (c : IsConvex u) : ∀ᶠ L in polarisations Q, u ∈ Deg L := CountableGenerateSets.basic ⟨u, c, rfl⟩

def modelConstantsCost (d : ℕ) [NeZero d] : TheoryConstantsCost := (exists_fit_thickSheaves d 0).choose

open Classical in
def direction (L : (convex Q).Convex) : Deg L := if h : majorant ∈ Deg L then ⟨_, h⟩ else 0

theorem direction_nonneg : 0 ≤ (direction L).1 := by unfold direction; split; exacts [fun p => (majorant_pos p).le, le_rfl]

abbrev theory (Y : X.Over) (L : (convex Q).Convex) : Sheaves Q := thickSheaves Y.Cᵐᵒᵖ (Y.all.cox L) (Y.all.regular L) (direction L)

variable {Y : X.Over}

theorem isTest_euler : (theory Y L).IsTest (fun _ => True) 1 fun M => (Cox.IsomorphismClass.out M.1).obj.chi 0 :=
  have t := Cox.isTest_chi (R := Y.Cᵐᵒᵖ) (Y.all.cox L) (Y.all.regular L) fun _ => True
  ⟨fun _ _ _ e => t.additive e, zero_le_one, fun {M} => t.le (M := M.1)⟩

theorem sub_mem_nef (p : 0 ≤ R) (c : IsConvex u) (h : IsConvex (R • L.1 - u)) : R • (theory Y L).H - u ∈ (theory Y L).Nef :=
  Y.all.nef_of_dom (u := R • L.1 - u) Y.Cᵐᵒᵖ p h (by simpa)

theorem polar_sub_mem (c : IsConvex u) (h : IsConvex (L.1 - u)) : (theory Y L).H - u ∈ (theory Y L).Nef := by
  simpa only [one_smul] using sub_mem_nef (Y := Y) (L := L) zero_le_one c (by rwa [one_smul])

theorem eventually_true {Φ : _ → Prop} (h : ∀ᶠ T in (whole Q).rich, Fit (modelConstantsCost d) T → Φ T) : ∀ᶠ L in polarisations Q, ∀ {X : Model Q d} (Y : X.Over), Φ (theory Y L) := by
  obtain ⟨s, sub, count, k⟩ := Space.exists_countable_of_eventually_rich h
  filter_upwards [(eventually_countable_ball count).2 fun _ m => eventually_deg (sub m), eventually_deg Divisors.majorant_mem] with L rich big X Y
  refine k _ (fun u m => (Y.all.mem_nef L).2 ⟨sub m, rich u m⟩) ((exists_fit_thickSheaves d 0).choose_spec _ _ _ _ direction_nonneg fun g => ?_)
  obtain ⟨U, c, le⟩ := Model.exists_convex_ge g
  rw [show direction L = ⟨_, big⟩ by simp [direction, big]]
  exact (Divisors.exists_le c).imp fun M h p => (le p).trans (le_of_abs_le (h p))

theorem convex_pt : IsConvex (Near.Line.pt (P := P)) := Divisors.sup_mem (Divisors.unit_mem Infinity.True.unit_snd) (Divisors.unit_mem (zero_mem _))

end FormsAsCovers.Summit.Exact
