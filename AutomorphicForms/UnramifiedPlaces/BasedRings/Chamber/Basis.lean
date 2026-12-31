import AutomorphicForms.UnramifiedPlaces.BasedRings.Chamber.Defs
set_option autoImplicit false
open Classical
noncomputable section
namespace UnramifiedPlaces.ChamberAlternants
variable {n : ℕ} {y : ChamberGroup n}
theorem monomial_add_weight (a b : WeightLattice n) : tm (a + b) = tm a * tm b := by simp [tm, AddMonoidAlgebra.single_mul_single]
theorem monomial_zero_weight : tm (0 : WeightLattice n) = 1 := rfl
@[simp] theorem map_term_weightLattice (s : WeightLattice n →+ WeightLattice n) (a) : mp s (tm a) = tm (s a) := by simp [mp, tm]
@[simp] theorem act_monomial₂ (w : y.W) (a) : y.act w (tm a) = tm (w • a) := map_term_weightLattice _ _
@[simp] theorem bar_monomial₂ (a : WeightLattice n) : bar (tm a) = tm (-a) := map_term_weightLattice _ _
theorem laurent_induction {p : WeightLaurentPolynomials n → Prop} (t : ∀ a, p (tm a)) (a : ∀ f g, p f → p g → p (f + g)) (s : ∀ (r : ℤ) f, p f → p (r • f)) (f) : p f := AddMonoidAlgebra.induction_on f t a s
theorem laurent_addHom_ext {M : Type} [AddCommGroup M] {f g : WeightLaurentPolynomials n →+ M} (h : ∀ a, f (tm a) = g (tm a)) (x) : f x = g x :=
  laurent_induction (p := fun x => f x = g x) h (fun a b p q => by simp only [map_add, p, q]) (fun r a p => by simp only [map_zsmul, p]) x
def co (η : WeightLattice n) : WeightLaurentPolynomials n →+ ℤ := AddMonoidHom.mk' (·.coeff η) fun _ _ => by simp
@[simp] theorem co_ap (η : WeightLattice n) (f) : co η f = f.coeff η := rfl
theorem coeff_zsmul_laurent (k : ℤ) (f : WeightLaurentPolynomials n) (η) : (k • f).coeff η = k * f.coeff η := map_zsmul (co η) k f
theorem co_sum {ι : Type} (s : Finset ι) (f : ι → WeightLaurentPolynomials n) (η) : (∑ i ∈ s, f i).coeff η = ∑ i ∈ s, (f i).coeff η := map_sum (co η) f s
theorem coeff_monomial_weight (a η : WeightLattice n) : (tm a).coeff η = if a = η then 1 else 0 := by simp [tm, Finsupp.single_apply]
theorem coeff_mul_monomial_weight (f : WeightLaurentPolynomials n) (a η) : (f * tm a).coeff η = f.coeff (η - a) :=
  laurent_addHom_ext (f := (co η).comp (AddMonoidHom.mulRight (tm a))) (g := co (η - a)) (fun b => by simp [← monomial_add_weight, coeff_monomial_weight, eq_sub_iff_add_eq]) f
theorem co_act (w : y.W) (f : WeightLaurentPolynomials n) (η) : (y.act w f).coeff η = f.coeff (w⁻¹ • η) :=
  laurent_addHom_ext (f := (co η).comp (y.act w).toAddMonoidHom) (g := co (w⁻¹ • η)) (fun b => by simp [coeff_monomial_weight, eq_inv_smul_iff]) f
theorem co_bar (f : WeightLaurentPolynomials n) (η) : (bar f).coeff η = f.coeff (-η) :=
  laurent_addHom_ext (f := (co η).comp bar.toAddMonoidHom) (g := co (-η)) (fun b => by simp [coeff_monomial_weight, neg_eq_iff_eq_neg]) f
@[simp] theorem bar_bar (f : WeightLaurentPolynomials n) : bar (bar f) = f := by ext η; simp [co_bar]
theorem act_bar (w : y.W) (f : WeightLaurentPolynomials n) : y.act w (bar f) = bar (y.act w f) := by ext η; simp [co_bar, co_act]
@[simp] theorem act_one (f : WeightLaurentPolynomials n) : y.act 1 f = f := by ext η; simp [co_act]
theorem act_r (w : y.W) (r : y.R0) : y.act w r.1 = r.1 := y.mem_invariants_iff.1 r.2 w
theorem eq_sum_coeff_smul_monomial₂ (f : WeightLaurentPolynomials n) : f = ∑ a ∈ f.coeff.support, f.coeff a • tm a := by
  ext η; simp only [co_sum, coeff_zsmul_laurent, coeff_monomial_weight]; simp +contextual [eq_comm]
theorem tr_bar (f : WeightLaurentPolynomials n) : (y.tr (bar f)).1 = bar (y.tr f).1 := by simp [ChamberGroup.tr, act_bar]
theorem ChamberGroup.Dom.add {a b : WeightLattice n} (p : y.Dom a) (q : y.Dom b) : y.Dom (a + b) := fun j w => by simpa using add_le_add (p j w) (q j w)
theorem dom_zero : y.Dom 0 := fun j w => by simp
theorem ChamberGroup.Dom.nsmul {a : WeightLattice n} (p : y.Dom a) (k : ℕ) : y.Dom (k • a) := k.rec (by simpa using dom_zero) fun k q => succ_nsmul a k ▸ q.add p
theorem deep (r : ℕ) : ∃ ρ : WeightLattice n, ∀ ν : WeightLattice n, (∀ i, |ν i| ≤ r) → y.Dom (ρ + ν) := by
  obtain ⟨ρ, h⟩ := y.rho
  induction r with
  | zero => exact ⟨0, fun ν p => by rw [show ν = 0 from funext fun i => by simpa using p i]; simpa using dom_zero⟩
  | succ r c =>
    obtain ⟨σ, c⟩ := c
    refine ⟨σ + ρ, fun ν p => ?_⟩
    have := (c (ν - fun i => (ν i).sign) fun i => ?_).add (b := ρ + fun i => (ν i).sign) (h _ fun i => ?_)
    · convert this using 1; abel
    all_goals have := p i; rcases lt_trichotomy (ν i) 0 with q | q | q <;> simp [q, Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg, abs_le] at this ⊢ <;> omega
theorem bdd (s : Finset (WeightLattice n)) : ∃ r : ℕ, ∀ a ∈ s, ∀ i, |a i| ≤ r :=
  ⟨(s ×ˢ Finset.univ).sup fun p => (p.1 p.2).natAbs, fun a m i => by rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.le_sup (f := fun p : WeightLattice n × Fin n => (p.1 p.2).natAbs) (b := (a, i)) (by simpa using m)⟩
theorem box (μ : WeightLattice n) (p : WeightLaurentPolynomials n → Prop) (a : ∀ f g, p f → p g → p (f + g)) (r : ∀ (r : y.R0) f, p f → p (r.1 * f)) (t : ∀ η, y.Dom η → p (tm (μ + η))) (f) : p f := by
  refine laurent_induction (fun η => ?_) a (fun k f q => by simpa using r k f q) f
  obtain ⟨c, hc⟩ := bdd {η - μ, 0}
  obtain ⟨κ, hk⟩ := deep (y := y) c
  let P : Polynomial (WeightLaurentPolynomials n) := ∏ w : y.W, (1 - Polynomial.C (tm (-(w • κ))) * Polynomial.X)
  have c0 : P.coeff 0 = 1 := by simp [P, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  have iv : ∀ i, P.coeff i ∈ y.R0 := fun i => y.mem_invariants_iff.2 fun w => by
    rw [← Polynomial.coeff_map]
    refine congrArg (Polynomial.coeff · i) ?_
    simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_one, act_monomial₂, smul_neg, smul_smul]
    exact Equiv.prod_comp (Equiv.mulLeft w) fun w : y.W => 1 - Polynomial.C (tm (-(w • κ))) * Polynomial.X
  have z : P.eval (tm κ) = 0 := by rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp [← monomial_add_weight, monomial_zero_weight])
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', c0, pow_zero, mul_one, ← eq_neg_iff_add_eq_zero] at z
  have pw : ∀ i : ℕ, tm κ ^ i = tm (i • κ) := fun i => i.rec (by simp [monomial_zero_weight]) fun i q => by rw [pow_succ, q, succ_nsmul, monomial_add_weight]
  rw [show tm η = ∑ i ∈ Finset.range P.natDegree, (-⟨_, iv (i + 1)⟩ : y.R0).1 * (tm κ ^ (i + 1) * tm η) by simp [← mul_assoc, ← Finset.sum_mul, z]]
  refine Finset.sum_induction _ p a (by simpa using r 0 _ (t 0 dom_zero)) fun i _ => r _ _ ?_
  have := t _ ((hk _ (hc (η - μ) (by simp))).add ((hk _ (hc 0 (by simp))).nsmul i))
  rw [pw, ← monomial_add_weight]; convert this using 2; rw [succ_nsmul, add_zero]; abel
namespace Dat
variable (d : Dat y)
def εA : d.A →ₗ[ℤ] ℤ := d.b.coord d.o
theorem trace_mul_star_basis (v u) : d.ε (v * d.s (d.b u)) = d.b.repr v u :=
  LinearMap.congr_fun (d.b.ext (f₁ := d.εA.comp (LinearMap.mulRight ℤ (d.s (d.b u)))) (f₂ := d.b.coord u) fun e => (d.ort e u).trans (by simp [Finsupp.single_apply])) v
theorem ε_s (v) : d.ε (d.s v) = d.ε v :=
  LinearMap.congr_fun (d.b.ext (f₁ := d.εA.comp d.s.toAddMonoidHom.toIntLinearMap) (f₂ := d.εA) fun e => by
    have := d.ort d.o e; rw [d.one, one_mul] at this; exact this.trans (by simp [εA, Finsupp.single_apply, eq_comm])) v
@[simp] theorem s_s (v) : d.s (d.s v) = v := d.b.repr.injective (Finsupp.ext fun u => by
  obtain ⟨u', e⟩ := d.du u
  obtain ⟨u'', e'⟩ := d.du u'
  have : u'' = u := by_contra fun q => by
    have a := d.ort u' u'; have b := d.ort u'' u
    rw [e', if_pos rfl] at a; rw [e, if_neg q, mul_comm, a] at b; exact one_ne_zero b
  rw [← trace_mul_star_basis, ← map_mul, ε_s, ← this, ← e', ← map_mul, ε_s, ← e, trace_mul_star_basis, this])
theorem tf {r : y.R0} {v} (z : r ≠ 0) (e : d.ι r * v = 0) : v = 0 := d.inj v fun Φ m => by
  have := congrArg Φ e; rw [map_mul, (d.hF Φ m).1, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_left fun q => z (Subtype.ext q)
theorem s_tr (f) : d.s (d.ι (y.tr f)) = d.ι (y.tr (bar f)) := (d.ιs _ _ (tr_bar f)).symm
end Dat
variable (d : Dat y) {G : d.A →+ WeightLaurentPolynomials n} {B : Finset d.E}
end UnramifiedPlaces.ChamberAlternants
