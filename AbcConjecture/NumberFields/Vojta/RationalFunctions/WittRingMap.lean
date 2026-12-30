module
public import AbcConjecture.NumberFields.Vojta.RationalFunctions.Statement
public import AbcConjecture.Foundations.WittJets.WittPolynomials.DiagonalLocus.IsobaricDegrees

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Rational.InputExists
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.V

variable {p : ℕ} [Fact p.Prime]

def barHom (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem barHom_apply {n : ℕ} {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    barHom p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

def towerBar (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : Jet K n ι :=
  (uni p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

variable {K : Type} [Field K] {n : ℕ}

def bottom {ι : Type} (hn : 0 < n) (l : ι) : Var fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem uni_coeff_zero {ι : Type} (hn : 0 < n) (l : ι) :
    (uni p (fun _ : ι => n) K l).coeff 0 = X (bottom hn l) := by
  simp [uni, hn, bottom]

omit [Fact p.Prime] in
theorem ev_uni_coeff_zero {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : Pt p ι S) (l : ι) :
    ev K _ x ((uni p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [uni_coeff_zero hn]
  exact ev_X (K := K) x _

theorem ev_towerBar {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : Pt p ι S) (l : ι) :
    ev K _ x (towerBar p K n l) = barHom p n S (x l) := by
  rw [towerBar, map_pow, ev_uni_coeff_zero hn, barHom_apply]

theorem towerBar_mem_dLe {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    towerBar p K n l ∈ weightedDegreeLE p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [towerBar, uni_coeff_zero hn, X_pow_eq_monomial]
  refine mem_dLe.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), deg, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [dv, bottom, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring

theorem towerBar_mem_one {ι : Type} (hn : 0 < n) (l : ι) : towerBar p K n l ∈ weightedDegreeLE p (fun _ : ι => n) K 1 1 :=
  towerBar_mem_dLe hn 1 l

theorem mem_dLe_of_le {ι : Type} {ω : ι → ℝ} {a b : ℝ} {A : Jet K n ι} (h : A ∈ weightedDegreeLE p _ K ω a) (hab : a ≤ b) :
    A ∈ weightedDegreeLE p _ K ω b :=
  mem_dLe.2 fun c hc => (mem_dLe.1 h c hc).trans hab

theorem mem_dLe_of_mem_dEq {ι : Type} {ω : ι → ℝ} {A : Jet K n ι} {c t₀ : ℝ} (hω : ∀ l, ω l ≤ t₀)
    (h : A ∈ dEq p _ K 1 c) : A ∈ weightedDegreeLE p _ K ω (t₀ * c) := by
  refine DiagonalLocus.dLe_of_le (ω' := fun _ => t₀) hω le_rfl (mem_dLe.2 fun a ha => le_of_eq ?_)
  rw [← mem_dEq.1 h a ha]
  simp only [deg, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem prod_mem_dLe {ι α : Type} (s : Finset α) (A : α → Jet K n ι) (d : α → ℝ)
    (h : ∀ a ∈ s, A a ∈ weightedDegreeLE p _ K 1 (d a)) : ∏ a ∈ s, A a ∈ weightedDegreeLE p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dLe_pow (Submodule.zero_mem (weightedDegreeLE p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact dLe_mul (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem ev_coeff_zero_wittEval {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (e : α → ι) (x : Pt p ι S)
    (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((wittEval p K (fun a => uni p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (wittEval p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (wittEval p K (fun a => uni p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (wittEval p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [wittEval, WittVector.map_coeff]
    · simp [wittEval, ev_uni_coeff_zero hn]
  exact DFunLike.congr_fun h F

theorem wittEval_specialize {γ α S : Type} [CommRing S] [Algebra K S] (c : γ → WittVector p K)
    (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    wittEval p K x (specialize c F) = evalAt (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (wittEval p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      evalAt (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [wittEval, evalAt]
  exact DFunLike.congr_fun h F

theorem ev_bar {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : Pt p ι S)
    (h : MvPolynomial ι K) : ev K _ x (bar p (fun _ : ι => n) K h) = aeval (fun l => barHom p n S (x l)) h := by
  have : (ev K _ x).comp (bar p (fun _ : ι => n) K) = aeval fun l => barHom p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, bar, aeval_X, aeval_X]
    show ev K _ x (towerBar p K n l) = _
    exact ev_towerBar hn x l
  exact DFunLike.congr_fun this h

theorem coeff_zero_pow_mem_dLe [CharP K p] {α : Type} (hn : 0 < n) (F : MvPolynomial α (WittVector p K)) :
    (wittEval p K (fun a => uni p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      weightedDegreeLE p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (wittEval p K (fun a => uni p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((barHom p n (Jet K n α)).comp (WittVector.map (algebraMap K (Jet K n α))))
        (fun a => towerBar p K n a) F := by
    rw [← barHom_apply, wittEval, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((barHom p n (Jet K n α)).comp (WittVector.map (algebraMap K (Jet K n α)))) (F.coeff a) =
      C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [barHom_apply, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (mem_dLe_of_le (prod_mem_dLe _ _ (fun l => (a l : ℝ) * 1)
    fun l _ => dLe_pow (towerBar_mem_one hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

section Homogenize
variable {σ : Type}

def homogenize (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

theorem degree_le_of_mem_support {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) {a : σ →₀ ℕ}
    (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem isHomogeneous_homogenize {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) :
    (homogenize e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := degree_le_of_mem_support he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem aeval_homogenize {S : Type} [CommRing S] [Algebra K S] {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S) (hx : ∀ l, x (some l) = x none * t l) :
    aeval x (homogenize e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [homogenize, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := degree_le_of_mem_support he ha
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ), Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) * ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by
        ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem homogenize_ne_zero {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (h0 : h ≠ 0) :
    homogenize e h ≠ 0 := by
  intro H
  have := aeval_homogenize (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm
end Homogenize

theorem vanishes_of_isAlgClosed {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : Jet K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : Pt p (α ⊕ β) S),
      (wittEval p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, wittEval p K (x ∘ Sum.inl) den * x (.inr l) = wittEval p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    Vanishes p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have hmap : ∀ F, wittEval p K (Pt.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (wittEval p K (x ∘ Sum.inl) F) := by
    intro F
    have : wittEval p K (Pt.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (wittEval p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [wittEval, WittVector.map_coeff]
      · simp [wittEval, Pt.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (Pt.map (j : S →+* AlgebraicClosure S) x)
    (by rw [hmap, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [hmap, hmap, ← hrel l, map_mul]; rfl)
  rw [← map_ev] at key
  exact hj (by rw [key, map_zero])

theorem mul_mul_of_mul_eq_one {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) : u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem coeff_zero_ne_zero {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) : y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem coordinate_injective {σ ν φ : Type} : Function.Injective (Free.coordinate (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [Free.coordinate]

def classTowers {ι ζ φ : Type} (s : Bool) (f : φ) : Option ζ → Free ι φ ⊕ Dependent ζ φ
  | none => .inl (Free.denominator f s)
  | some i => .inr (some (f, s, i))

theorem classTowers_injective {ι ζ φ : Type} (s : Bool) (f : φ) : Function.Injective (classTowers (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [classTowers]

section Forms
variable (p K n) {ι ζ φ : Type} [Fintype φ]

def classSum (j : Fin 4) (s : Bool) (R' : φ → Jet K n (Option ζ)) : Jet K n (Free ι φ ⊕ Dependent ζ φ) :=
  ∑ f, towerBar p K n (.inl (.inr (.inl (f, j)))) * pull p K n (classTowers s f) (R' f)

def formSum (R' : φ → Jet K n (Option ζ)) : Jet K n (Free ι φ ⊕ Dependent ζ φ) :=
  towerBar p K n (.inl (.inr (.inr 1))) * classSum p K n 2 true R'

def formQuotient (R' : φ → Jet K n (Option ζ)) : Jet K n (Free ι φ ⊕ Dependent ζ φ) :=
  classSum p K n 3 false R' + towerBar p K n (.inr none) * classSum p K n 2 true R'

def formCoefficient {γ σ ν : Type} (c' : Option γ → WittVector p K) (cof : MvPolynomial (Option γ ⊕ Free (σ ⊕ ν) φ) ℤ)
    (A' : Jet K n (Option σ)) : Jet K n (Free (σ ⊕ ν) φ) :=
  (wittEval p K (fun a => uni p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    pull p K n Free.coordinate A'
end Forms

end AbcNumberFields.V.Rational.InputExists
