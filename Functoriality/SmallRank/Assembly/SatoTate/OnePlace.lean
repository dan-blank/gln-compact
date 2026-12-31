import Functoriality.SmallRank.RepresentationTheory.BasedRings.GaloisEmbeddings
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Functoriality.SmallRank.Algebra.LaurentPolynomials.LeadingTermUnits
import Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
import Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.SeparatingDirection
import Functoriality.SmallRank.Statements.SatoTate.SatakeClasses
import Functoriality.SmallRank.AutomorphicForms.SatoTate.Main
import Functoriality.SmallRank.RepresentationTheory.BasedRings.SeparatingLinearForm
import Functoriality.SmallRank.RepresentationTheory.BasedRings.GradedRingOfWords
section
open Filter Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂.MassSumInduction
variable {n : ℕ}

theorem cs_add {A : Type} [AddCommMonoid A] (c c' : ShiftOperatorAlgebra n) (h : W n → O → A)
    (h0 : ∀ g, h g 0 = 0) (ha : ∀ g x y, h g (x + y) = h g x + h g y) :
    (c + c').coeff.sum h = c.coeff.sum h + c'.coeff.sum h := by
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' h0 ha

theorem cs_single {A : Type} [AddCommMonoid A] (g : W n) (x : O) (h : W n → O → A)
    (h0 : ∀ g, h g 0 = 0) : (AddMonoidAlgebra.single g x : ShiftOperatorAlgebra n).coeff.sum h = h g x := by
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (h0 g)

theorem red_add (w : ℤ) (c c' : ShiftOperatorAlgebra (n + 1)) : red w (c + c') = red w c + red w c' :=
  cs_add c c' _ (fun g => by simp) (fun g x y => by simp [add_mul, AddMonoidAlgebra.single_add])

theorem red_single (w : ℤ) (g : W (n + 1)) (x : O) :
    red w (AddMonoidAlgebra.single g x : ShiftOperatorAlgebra (n + 1)) =
      AddMonoidAlgebra.single (Fin.tail g) (x * yy (w * g 0)) :=
  cs_single g x _ (fun g => by simp)

theorem red_zero (w : ℤ) : red w (0 : ShiftOperatorAlgebra (n + 1)) = 0 := by simp [red]

end SchurFunctorLifts.FibreRecurrence₂.MassSumInduction
end
end
section
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂
namespace ReducedTopTermMass
variable {n : ℕ}

theorem red_add (w : ℤ) (c c' : ShiftOperatorAlgebra (n + 1)) : red w (c + c') = red w c + red w c' := by
  unfold red
  rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (by simp) (by simp [add_mul])

theorem red_zero (w : ℤ) : red w (0 : ShiftOperatorAlgebra (n + 1)) = 0 := by
  simp [red]

theorem red_single (w : ℤ) (g : W (n + 1)) (a : O) :
    red w (AddMonoidAlgebra.single g a) = AddMonoidAlgebra.single (Fin.tail g) (a * yy (w * g 0)) := by
  unfold red
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.sum_single_index (by simp)

def reduceOperatorAddHom (w : ℤ) : ShiftOperatorAlgebra (n + 1) →+ ShiftOperatorAlgebra n where
  toFun := red w
  map_zero' := red_zero w
  map_add' := red_add w

theorem red_eq (w : ℤ) (c : ShiftOperatorAlgebra (n + 1)) : red w c = reduceOperatorAddHom w c := rfl

theorem tail_unitVector_zero : Fin.tail (er (0 : Fin (n + 1)) : W (n + 1)) = 0 := by
  funext i; simp [Fin.tail, er]

theorem tail_unitVector_succ (q : Fin n) : Fin.tail (er q.succ : W (n + 1)) = er q := by
  funext i; simp [Fin.tail, er, Pi.single_apply]

theorem tail_neg (g : W (n + 1)) : Fin.tail (-g) = -Fin.tail g := by
  funext i; simp [Fin.tail]

theorem red_rec (hy : yy 0 = 1) (w : ℤ) (l : O) :
    red w (∑ q, tau (er q) - cst l : ShiftOperatorAlgebra (n + 1)) = ∑ q, tau (er q) - cst (l - yy w) := by
  rw [red_eq, map_sub, map_sum, Fin.sum_univ_succ, map_sub]
  have h0 : reduceOperatorAddHom w (tau (er (0 : Fin (n + 1)))) = cst (yy w) := by
    rw [← red_eq, tau, red_single, tail_unitVector_zero]
    simp [er, cst]
  have h1 : ∀ q : Fin n, reduceOperatorAddHom w (tau (er q.succ)) = tau (er q) := by
    intro q
    rw [← red_eq, tau, red_single, tail_unitVector_succ]
    simp [er, tau, hy]
  have h2 : reduceOperatorAddHom w (cst l : ShiftOperatorAlgebra (n + 1)) = cst l := by
    rw [← red_eq]
    have : (cst l : ShiftOperatorAlgebra (n + 1)) = AddMonoidAlgebra.single 0 l := rfl
    rw [this, red_single]
    have e : Fin.tail (0 : W (n + 1)) = 0 := rfl
    simp [e, hy, cst]
  simp only [h0, h1, h2]
  ring

theorem red_rec' (hy : yy 0 = 1) (w : ℤ) (l : O) :
    red w (∑ q, tau (-er q) - cst l : ShiftOperatorAlgebra (n + 1)) = ∑ q, tau (-er q) - cst (l - yy (-w)) := by
  rw [red_eq, map_sub, map_sum, Fin.sum_univ_succ, map_sub]
  have h0 : reduceOperatorAddHom w (tau (-er (0 : Fin (n + 1)))) = cst (yy (-w)) := by
    rw [← red_eq, tau, red_single, tail_neg, tail_unitVector_zero]
    simp [er, cst]
  have h1 : ∀ q : Fin n, reduceOperatorAddHom w (tau (-er q.succ)) = tau (-er q) := by
    intro q
    rw [← red_eq, tau, red_single, tail_neg, tail_unitVector_succ]
    simp [er, tau, hy]
  have h2 : reduceOperatorAddHom w (cst l : ShiftOperatorAlgebra (n + 1)) = cst l := by
    rw [← red_eq]
    have : (cst l : ShiftOperatorAlgebra (n + 1)) = AddMonoidAlgebra.single 0 l := rfl
    rw [this, red_single]
    have e : Fin.tail (0 : W (n + 1)) = 0 := rfl
    simp [e, hy, cst]
  simp only [h0, h1, h2]
  ring

theorem pol_monomial (k : ℕ) (a : O) (g : W n) :
    pol (monomial k a) g = AddMonoidAlgebra.single (k • g) a := by
  unfold pol tau
  rw [eval₂_monomial, AddMonoidAlgebra.single_pow]
  have : (cst a : ShiftOperatorAlgebra n) = AddMonoidAlgebra.single 0 a := rfl
  rw [this, AddMonoidAlgebra.single_mul_single]
  simp

theorem red_pol (hy : yy 0 = 1) (w : ℤ) (P : O[X]) (g : W (n + 1)) (hg : g 0 = 0) :
    red w (pol P g) = pol P (Fin.tail g) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : ∀ (r s : O[X]) (g : W n), pol (r + s) g = pol r g + pol s g := fun r s g => eval₂_add _ _
    have e' : pol (p + q) g = pol p g + pol q g := eval₂_add _ _
    rw [e', red_add, hp, hq, e]
  | monomial k a =>
    rw [pol_monomial, pol_monomial, red_single]
    have e : Fin.tail (k • g) = k • Fin.tail g := by funext i; simp [Fin.tail]
    have e2 : (k • g) 0 = 0 := by simp [hg]
    rw [e, e2]
    simp [hy]

theorem exists_lim (hadd : ∀ a b, yy (a + b) = yy a * yy b) (hy : yy 0 = 1) {a : ℤ → O} {w : ℤ}
    (h : ∀ᶠ j : ℤ in atTop, a (j + 1) = yy w * a j) :
    ∃ f, ∀ᶠ j : ℤ in atTop, a j = yy (w * j) * f := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h
  refine ⟨yy (-(w * J)) * a J, eventually_atTop.2 ⟨J, fun j hj => ?_⟩⟩
  induction j, hj using Int.le_induction with
  | base => rw [← mul_assoc, ← hadd, add_neg_cancel, hy, one_mul]
  | succ j hj ih =>
    rw [hJ j hj, ih, ← mul_assoc, ← hadd]
    congr 2
    ring

theorem op_sum (hOp : OperatorRules) (F : W n → O) {ι : Type} (s : Finset ι) (c : ι → ShiftOperatorAlgebra n) (M : W n) :
    op (∑ q ∈ s, c q) F M = ∑ q ∈ s, op (c q) F M := by
  obtain ⟨hadd, -, -, -, -, -, hz, -⟩ := hOp n F
  induction s using Finset.induction_on with
  | empty => simp [hz]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

theorem op_rec (hOp : OperatorRules) (F : W n → O) (g : Fin n → W n) (l : O) (M : W n) :
    op (∑ q, tau (g q) - cst l) F M = ∑ q, F (M + g q) - l * F M := by
  obtain ⟨-, hsub, -, -, ht, hc, -⟩ := hOp n F
  rw [hsub, op_sum hOp, hc]
  simp only [ht]

theorem op_red (hOp : OperatorRules) (hadd : ∀ a b, yy (a + b) = yy a * yy b) {H : W (n + 1) → O} {F : W n → O} {w : ℤ}
    (hF : ∀ᶠ M' in deep n, ∀ᶠ j : ℤ in atTop, H (Fin.cons j M' : W (n + 1)) = yy (w * j) * F M')
    (c : ShiftOperatorAlgebra (n + 1)) :
    ∀ᶠ M' in deep n, ∀ᶠ j : ℤ in atTop,
      op c H (Fin.cons j M' : W (n + 1)) = yy (w * j) * op (red w c) F M' := by
  obtain ⟨aH, -, -, sH, -, -, zH, -⟩ := hOp (n + 1) H
  obtain ⟨aF, -, -, sF, -, -, zF, -⟩ := hOp n F
  induction c using AddMonoidAlgebra.induction_linear with
  | zero =>
    refine Eventually.of_forall fun M' => Eventually.of_forall fun j => ?_
    rw [red_zero, zH, zF, mul_zero]
  | add c c' h h' =>
    filter_upwards [h, h'] with M' h1 h2
    filter_upwards [h1, h2] with j h3 h4
    rw [aH, h3, h4, red_add, aF, mul_add]
  | single g a =>
    filter_upwards [deep_shift_ev (tl g) hF] with M' h1
    have h2 := (tendsto_atTop_add_const_right atTop (g 0) tendsto_id).eventually h1
    filter_upwards [h2] with j h3
    simp only [id] at h3
    rw [sH, cons_add, h3, red_single, sF]
    have e : Fin.tail g = tl g := rfl
    rw [e, mul_add, hadd]
    ring

theorem kl_red (hOp : OperatorRules) (hadd : ∀ a b, yy (a + b) = yy a * yy b) (hy : yy 0 = 1)
    {H : W (n + 1) → O} {F : W n → O} {w : ℤ}
    (hF : ∀ᶠ M' in deep n, ∀ᶠ j : ℤ in atTop, H (Fin.cons j M' : W (n + 1)) = yy (w * j) * F M')
    {c : ShiftOperatorAlgebra (n + 1)} (hc : OperatorAnnihilates c H) : OperatorAnnihilates (red w c) F := by
  have h1 := mem_deep_succ.1 hc
  filter_upwards [h1, op_red hOp hadd hF c] with M' h2 h3
  obtain ⟨j, h4, h5⟩ := (h2.and h3).exists
  rw [h4] at h5
  have h6 : yy (-(w * j)) * (yy (w * j) * op (red w c) F M') = op (red w c) F M' := by
    rw [← mul_assoc, ← hadd, neg_add_cancel, hy, one_mul]
  rw [← h6, ← h5, mul_zero]

end ReducedTopTermMass
end SchurFunctorLifts.FibreRecurrence₂
end
end
section
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂
namespace ReducedTopTermMass
variable {n : ℕ}

theorem cons_add_smul (j : ℤ) (M' : W n) (i : ℕ) :
    (Fin.cons j M' : W (n + 1)) + i • er (0 : Fin (n + 1)) = Fin.cons (j + i) M' := by
  funext q; refine Fin.cases ?_ (fun q => ?_) q <;> simp [er]

theorem spread {ι : Type} [Fintype ι] {X : ℝ} {ρ : O →+* ℝ} (hρ : ∀ f, ρ f = rv X f) (f : ι → O)
    (h : ∑ q, f q = 0) (hA : ∀ q, 0 ≤ rv X (f q) ∧ (rv X (f q) = 0 → f q = 0)) (q : ι) : f q = 0 := by
  have h1 : ∑ q, rv X (f q) = 0 := by
    simp only [← hρ]
    rw [← map_sum, h, map_zero]
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => (hA q).1).1 h1 q (Finset.mem_univ q)
  exact (hA q).2 h2

theorem isRadiallyDominated_of_top_relation (hOp : OperatorRules) (hEv : MonomialValueRules) (hTA : TopA) {G : W (n + 1) → O} {F : W n → O} {w : ℤ} {T' : Multiset ℤ}
    {l l' : O} (hG : IsRadiallyDominated G) (hw : ∀ x ∈ T', x ≤ w)
    (hl : OperatorAnnihilates (∑ q, tau (er q) - cst l) F) (hl' : OperatorAnnihilates (∑ q, tau (-er q) - cst l') F)
    (hF : ∀ᶠ M' in deep n, ∀ᶠ j : ℤ in atTop,
      op (pol (pp 1 T') (er 0)) G (Fin.cons j M' : W (n + 1)) = yy (w * j) * F M')
    (hN : ¬ ∀ᶠ M in deep (n + 1), op (pol (pp 1 T') (er 0)) G M = 0) : IsRadiallyDominated F := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrho, -, -, -, hcirc, -⟩ := hEv
  obtain ⟨-, -, -, -, -, -, -, polarization_condition, -⟩ := hOp (n + 1) G
  intro X hX
  have hX0 : 0 < X := by linarith
  obtain ⟨C, hC⟩ := hG X hX
  obtain ⟨C', hC'⟩ := hTA T' w X C hw hX
  obtain ⟨ρ, hρ⟩ := hrho X hX0
  have hB : ∀ᶠ M' in deep n, 0 ≤ rv X (F M') ∧
      ∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h (F M')‖ ≤ C' * rv X (F M') := by
    filter_upwards [mem_deep_succ.1 hC, hF] with M' h1 h2
    refine hC' (fun j => G (Fin.cons j M' : W (n + 1))) (F M')
      (h1.mono fun j hj => ⟨hj.1.le, hj.2⟩) (h2.mono fun j hj => ?_)
    rw [← hj, polarization_condition]
    simp only [cons_add_smul]
  have hA : ∀ᶠ M' in deep n, 0 ≤ rv X (F M') ∧ (rv X (F M') = 0 → F M' = 0) := by
    filter_upwards [hB] with M' h
    refine ⟨h.1, fun h0 => hcirc X _ hX0 fun z hz => ?_⟩
    have := h.2 z hz
    rw [h0, mul_zero] at this
    exact norm_le_zero_iff.1 this
  let A : W n → Prop := fun M => 0 ≤ rv X (F M) ∧ (rv X (F M) = 0 → F M = 0)
  have hp : ∀ᶠ M in deep n, (0 ≤ rv X (F M) ∧ ∀ h : ℂˣ, ‖(h : ℂ)‖ = X → ‖vl h (F M)‖ ≤ C' * rv X (F M)) ∧
      A M ∧ (∀ q, A (M + er q)) ∧ (∀ q, A (M + -er q)) ∧
      (∑ q, F (M + er q) = l * F M) ∧ (∑ q, F (M + -er q) = l' * F M) := by
    have e1 : ∀ᶠ M in deep n, ∀ q : Fin n, A (M + er q) :=
      eventually_all.2 fun q => deep_shift_ev (er q) hA
    have e2 : ∀ᶠ M in deep n, ∀ q : Fin n, A (M + -er q) :=
      eventually_all.2 fun q => deep_shift_ev (-er q) hA
    filter_upwards [hB, hA, e1, e2, hl, hl'] with M h1 h2 h3 h4 h5 h6
    rw [op_rec hOp] at h5 h6
    exact ⟨h1, h2, h3, h4, sub_eq_zero.1 h5, sub_eq_zero.1 h6⟩
  obtain ⟨D, hD, hDp, hconn⟩ := deep_conn hp
  by_cases h0 : ∃ M₀ ∈ D, F M₀ = 0
  · exfalso
    obtain ⟨M₀, hM₀, hz⟩ := h0
    have hall := hconn (fun M => F M = 0) M₀ hM₀ hz (by
      intro M hM r hMr
      constructor
      · intro h
        obtain ⟨-, -, h3, -, h5, -⟩ := hDp M hM
        rw [h, mul_zero] at h5
        exact spread hρ (fun q => F (M + er q)) h5 h3 r
      · intro h
        obtain ⟨-, -, -, h4, -, h6⟩ := hDp _ hMr
        rw [h, mul_zero] at h6
        have := spread hρ (fun q => F (M + er r + -er q)) h6 h4 r
        simpa using this)
    refine hN (mem_deep_succ.2 ?_)
    filter_upwards [hF, hD] with M' h1 h2
    refine h1.mono fun j hj => ?_
    rw [hj, hall M' h2, mul_zero]
  · refine ⟨C', ?_⟩
    filter_upwards [hD] with M hM
    obtain ⟨h1, h2, -⟩ := hDp M hM
    exact ⟨lt_of_le_of_ne h2.1 fun e => h0 ⟨M, hM, h2.2 e.symm⟩, h1.2⟩

theorem mass_sub_univariateMonomial (l : O) (a : ℤ) : mass (l - yy a) = mass l - 1 := by
  have h : mass (yy a) = 1 := mass_monomial₂ _
  rw [mass_eq] at h ⊢
  rw [map_sub, h, mass_eq]

theorem top_core (hOp : OperatorRules) (hEv : MonomialValueRules) (hTA : TopA) {G : W (n + 1) → O} {w : ℤ} {T' : Multiset ℤ}
    (hG : Inv G) (hw : ∀ x ∈ T', x ≤ w) (hK : OperatorAnnihilates (pol (pp 1 (w ::ₘ T')) (er 0)) G)
    (hN : ¬ OperatorAnnihilates (pol (pp 1 T') (er 0)) G) :
    ∃ F : W n → O, Inv F ∧ ∀ c, OperatorAnnihilates c G → OperatorAnnihilates (red w c) F := by
  have hadd : ∀ a b, yy (a + b) = yy a * yy b := hEv.1
  have hy : yy 0 = 1 := hEv.2.1
  obtain ⟨-, -, hmul, -, -, -, -, -, -, hk2, -⟩ := hOp (n + 1) G
  set H : W (n + 1) → O := op (pol (pp 1 T') (er 0)) G with hH
  obtain ⟨-, hsub, -, -, ht, hc, -⟩ := hOp (n + 1) H
  have hfac : pol (pp 1 (w ::ₘ T')) (er 0) =
      (tau (er 0) - cst (yy w)) * pol (pp 1 T') (er (0 : Fin (n + 1))) := by
    simp [pp, pol, eval₂_mul, eval₂_sub]
  have hrec : ∀ᶠ M in deep (n + 1), H (M + er 0) = yy w * H M := by
    refine Filter.Eventually.mono hK fun M h => ?_
    rw [hfac, hmul, ← hH, hsub, ht, hc] at h
    exact sub_eq_zero.1 h
  have hex : ∀ M' : W n, ∃ f : O, (∀ᶠ j : ℤ in atTop, H (Fin.cons (j + 1) M' : W (n + 1)) =
      yy w * H (Fin.cons j M' : W (n + 1))) →
      ∀ᶠ j : ℤ in atTop, H (Fin.cons j M' : W (n + 1)) = yy (w * j) * f := by
    intro M'
    by_cases h : ∀ᶠ j : ℤ in atTop, H (Fin.cons (j + 1) M' : W (n + 1)) = yy w * H (Fin.cons j M' : W (n + 1))
    · obtain ⟨f, hf⟩ := exists_lim hadd hy (a := fun j => H (Fin.cons j M' : W (n + 1))) h
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose F hF0 using hex
  have hF : ∀ᶠ M' in deep n, ∀ᶠ j : ℤ in atTop, H (Fin.cons j M' : W (n + 1)) = yy (w * j) * F M' := by
    refine (mem_deep_succ.1 hrec).mono fun M' h => hF0 M' (h.mono fun j hj => ?_)
    rwa [cons_add_unitWeight_zero] at hj
  have hkill : ∀ c, OperatorAnnihilates c G → OperatorAnnihilates (red w c) F := fun c hcG => kl_red hOp hadd hy hF (hk2 c _ hcG)
  obtain ⟨hD, ⟨l, l', hm, hm', hl, hl'⟩, hP⟩ := hG
  have h1 : OperatorAnnihilates (∑ q, tau (er q) - cst (l - yy w)) F := by
    have := hkill _ hl
    rwa [red_rec hy] at this
  have h2 : OperatorAnnihilates (∑ q, tau (-er q) - cst (l' - yy (-w))) F := by
    have := hkill _ hl'
    rwa [red_rec' hy] at this
  refine ⟨F, ⟨isRadiallyDominated_of_top_relation hOp hEv hTA hD hw h1 h2 hF hN, ⟨_, _, ?_, ?_, h1, h2⟩, fun r => ?_⟩, hkill⟩
  · rw [mass_sub_univariateMonomial, hm]; push_cast; ring
  · rw [mass_sub_univariateMonomial, hm']; push_cast; ring
  · obtain ⟨P, hP0, hPK⟩ := hP r.succ
    refine ⟨P, hP0, ?_⟩
    have := hkill _ hPK
    rwa [red_pol hy _ _ _ (by simp [er]), tail_unitVector_succ] at this

end ReducedTopTermMass

theorem top : Top := by
  intro hOp hEv hTA n G T hG hT
  have hex : ∃ k, ∃ T : Multiset ℤ, T.card = k ∧ OperatorAnnihilates (pol (pp 1 T) (er 0)) G := ⟨_, T, rfl, hT⟩
  obtain ⟨S, hS, hK⟩ := Nat.find_spec hex
  have hmin : ∀ T' : Multiset ℤ, T'.card < S.card → ¬ OperatorAnnihilates (pol (pp 1 T') (er 0)) G := by
    intro T' h hk
    rw [hS] at h
    exact Nat.find_min hex h ⟨T', rfl, hk⟩
  have hne : S ≠ 0 := by
    rintro rfl
    have h1 : ∀ᶠ M in deep (n + 1), G M = 0 := by
      obtain ⟨-, -, -, -, -, hc, -⟩ := (hOp (n + 1) G)
      refine Filter.Eventually.mono hK fun M h => ?_
      have e : pol (pp 1 (0 : Multiset ℤ)) (er (0 : Fin (n + 1))) = cst 1 := by simp [pp, pol]
      rw [e, hc, one_mul] at h
      exact h
    obtain ⟨C, hC⟩ := hG.1 2 (by norm_num)
    obtain ⟨M, h2, h3⟩ := (h1.and hC).exists
    obtain ⟨ρ, hρ⟩ := hEv.2.2.2.2.2.2.2.2.2.2.1 2 (by norm_num)
    have := h3.1
    rw [h2, ← hρ, map_zero] at this
    exact lt_irrefl _ this
  obtain ⟨w, hwS, hw⟩ := Multiset.exists_max_image id hne
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hwS
  obtain ⟨F, h1, h2⟩ := ReducedTopTermMass.top_core hOp hEv hTA hG (fun x hx => hw x (Multiset.mem_cons_of_mem hx)) hK
    (hmin T' (by simp))
  exact ⟨w, F, h1, h2⟩

end SchurFunctorLifts.FibreRecurrence₂

end
end
section
open Filter Topology Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂.EvaluationNormBounds

def ExponentsBoundedAboveBy (A : ℤ) (f : O) : Prop := ∀ w, f.coeff w ≠ 0 → w 0 ≤ A
def top (f : O) : ℤ := ofLex (ld f) 0

theorem le_top {f : O} {w : W 1} (h : f.coeff w ≠ 0) : w 0 ≤ top f := by
  have h1 := le_leadingExp_of_coeff_ne_zero h
  rcases h1.lt_or_eq with h2 | h2
  · obtain ⟨i, -, hi⟩ := h2
    have : i = 0 := Subsingleton.elim _ _
    subst this
    exact hi.le
  · rw [top, ← h2]; exact le_rfl

theorem top_mul {f g : O} (hf : f ≠ 0) (hg : g ≠ 0) : top (f * g) = top f + top g := by
  simp only [top, leadingExp_mul hf hg]; rfl

theorem top_le {A : ℤ} {f : O} (h : ExponentsBoundedAboveBy A f) (hf : f ≠ 0) : top f ≤ A := h _ (coeff_leadingExp_ne_zero hf)

theorem ExponentsBoundedAboveBy.mono {A A' : ℤ} {f : O} (h : ExponentsBoundedAboveBy A f) (hA : A ≤ A') : ExponentsBoundedAboveBy A' f := fun w hw => (h w hw).trans hA

theorem ExponentsBoundedAboveBy.mul {A A' : ℤ} {f g : O} (h : ExponentsBoundedAboveBy A f) (h' : ExponentsBoundedAboveBy A' g) : ExponentsBoundedAboveBy (A + A') (f * g) := fun w hw => by
  have hf : f ≠ 0 := by rintro rfl; simp at hw
  have hg : g ≠ 0 := by rintro rfl; simp at hw
  have h1 := le_top hw
  rw [top_mul hf hg] at h1
  have := top_le h hf
  have := top_le h' hg
  omega

theorem ExponentsBoundedAboveBy.sum {ι : Type*} (s : Finset ι) (g : ι → O) (A : ℤ) (h : ∀ i ∈ s, ExponentsBoundedAboveBy A (g i)) :
    ExponentsBoundedAboveBy A (∑ i ∈ s, g i) := fun w hw => by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hw
  obtain ⟨i, hi, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  exact h i hi w h1

theorem ExponentsBoundedAboveBy.neg {A : ℤ} {f : O} (h : ExponentsBoundedAboveBy A f) : ExponentsBoundedAboveBy A (-f) := fun w hw => h w (by simpa using hw)

end SchurFunctorLifts.FibreRecurrence₂.EvaluationNormBounds
end
end
section
open Filter Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.FibreRecurrence₂
namespace FibrePolynomialProduct
variable {n : ℕ}

theorem op_sum (hO : OperatorRules) (F : W n → O) {ι : Type} (s : Finset ι) (c : ι → ShiftOperatorAlgebra n) (M : W n) :
    op (∑ i ∈ s, c i) F M = ∑ i ∈ s, op (c i) F M := by
  obtain ⟨hadd, -, -, -, -, -, h0, -⟩ := hO n F
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

end FibrePolynomialProduct
end SchurFunctorLifts.FibreRecurrence₂
end
end
