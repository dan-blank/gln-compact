import Functoriality.SmallRank.AutomorphicForms.GlobalIntertwiningOperator.SphericalData
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Functoriality.SmallRank.LFunctions.LocalFactors.IdealEigenvectors
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E8
open AdelicSymplecticBasics LocalZetaIntegrals LocalFactorsTheory
theorem eq_left {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (X : ℝ) {B : Set ℂ}
    (hB : B.Countable) (h : ∀ s : ℂ, s.re < -X → s ∉ B → f s = g s) (s) : f s = g s := by
  by_contra hs
  have h0 : (f - g) ≠ 0 := fun e => hs (sub_eq_zero.1 (congrFun e s))
  have o : IsOpen {s : ℂ | s.re < -X} := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨t, h1, h2⟩ := ((hB.union (GlobalIntertwining.zeros_count (hf.sub hg) h0)).dense_compl ℝ).inter_open_nonempty _ o
    ⟨(-X - 1 : ℝ), by simp⟩
  exact h2 (by_contra fun c => c (Or.inr (sub_eq_zero.2 (h t h1 fun b => c (Or.inl b)))))
theorem exists_pt {Z K : ℂ → ℂ} {X Y : ℝ} (hZ : DifferentiableOn ℂ Z {s | X < s.re}) {s₀ : ℂ} (h0 : X < s₀.re)
    (h1 : Z s₀ ≠ 0) (hK : Differentiable ℂ K) (hK0 : K ≠ 0) : ∃ s : ℂ, Y < s.re ∧ Z s ≠ 0 ∧ K s ≠ 0 := by
  by_contra hc
  have o : ∀ Y, IsOpen {s : ℂ | Y < s.re} := fun Y => isOpen_lt continuous_const (by fun_prop)
  have ha := hZ.analyticOnNhd (o X)
  have pc := (convex_halfSpace_re_gt X).isPreconnected
  have e := (ha.mul (hK.differentiableOn.analyticOnNhd (o X))).eqOn_zero_of_preconnected_of_eventuallyEq_zero pc
    (z₀ := (max X Y + 1 : ℝ)) (by simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; linarith [le_max_left X Y])
    (((o Y).eventually_mem (by simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; linarith [le_max_right X Y])).mono
      fun s hs => by_contra fun c => hc ⟨s, hs, left_ne_zero_of_mul c, right_ne_zero_of_mul c⟩)
  rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero ha (hK.differentiableOn.analyticOnNhd (o X)) e pc
    with a | a
  · exact h1 (a _ h0)
  · exact hK0 (LF.eq_of_half hK (differentiable_const 0) 1 X one_ne_zero fun s hs => a s (by simpa using hs))
def Side (Z Zs gn gd a b N G : ℂ → ℂ) : Prop := ∃ (II D A B R : ℂ → ℂ) (c : ℂ) (X : ℝ) (Bad : Set ℂ),
  Differentiable ℂ II ∧ Differentiable ℂ D ∧ Differentiable ℂ A ∧ Differentiable ℂ B ∧ Differentiable ℂ R ∧
  D ≠ 0 ∧ A ≠ 0 ∧ c ≠ 0 ∧ Bad.Countable ∧ (∀ s : ℂ, X < s.re → II s * R s = D s * Z s * c * A s) ∧
  (∀ s : ℂ, s.re < -X → s ∉ Bad → II s * R s * b s = D s * Zs s * B s * a s * c) ∧
  ∀ s, A s * (gd s * G s) = B s * (gn s * N s)
theorem cross {Z Zs gn gd a b N G a' b' N' G' : ℂ → ℂ} (h : Side Z Zs gn gd a b N G)
    (h' : Side Z Zs gn gd a' b' N' G') (hZ : ∀ K : ℂ → ℂ, Differentiable ℂ K → K ≠ 0 → ∀ Y, ∃ s : ℂ, Y < s.re ∧ Z s ≠ 0 ∧ K s ≠ 0)
    (dg : Differentiable ℂ gd) (g0 : gd ≠ 0) (da : Differentiable ℂ a) (db : Differentiable ℂ b)
    (dN : Differentiable ℂ N) (dG : Differentiable ℂ G) (da' : Differentiable ℂ a') (db' : Differentiable ℂ b')
    (dN' : Differentiable ℂ N') (dG' : Differentiable ℂ G') (s) :
    a s * G s * (b' s * N' s) = a' s * G' s * (b s * N s) := by
  obtain ⟨II, D, A, B, R, c, X, Bad, d1, d2, d3, d4, d5, n1, n2, n3, hB, e1, e2, e3⟩ := h
  obtain ⟨II', D', A', B', R', c', X', Bad', d1', d2', d3', d4', d5', n1', n2', n3', hB', e1', e2', e3'⟩ := h'
  have ne : ∀ {f : ℂ → ℂ}, f ≠ 0 → ∃ s, f s ≠ 0 := fun h => Function.ne_iff.1 h
  have E := LF.eq_of_half (f := fun s => II s * R s * (D' s * c' * A' s)) (g := fun s => II' s * R' s * (D s * c * A s))
    (by fun_prop) (by fun_prop) 1 (max X X') one_ne_zero fun s hs => by
      rw [one_mul, max_lt_iff] at hs
      rw [e1 s hs.1, e1' s hs.2]; ring
  have F := eq_left (f := fun s => II s * R s * b s * (D' s * B' s * a' s * c'))
    (g := fun s => II' s * R' s * b' s * (D s * B s * a s * c)) (by fun_prop) (by fun_prop) (max X X')
    (hB.union hB') fun s hs hb => by
      rw [e2 s (by linarith [le_max_left X X']) fun h => hb (Or.inl h),
        e2' s (by linarith [le_max_right X X']) fun h => hb (Or.inr h)]; ring
  obtain ⟨t, t1, t2, t3⟩ := hZ (fun s => (D s * A s) * (D' s * A' s) * gd s) (by fun_prop)
    (LF.mul_ne (by fun_prop) dg (ne (LF.mul_ne (by fun_prop) (by fun_prop) (ne (LF.mul_ne d2 d3 (ne n1) (ne n2)))
      (ne (LF.mul_ne d2' d3' (ne n1') (ne n2'))))) (ne g0)) X
  refine E1.cancel1 (A := fun s => II s * R s * (D' s * c' * A' s) * gd s)
    (f := fun s => a s * G s * (b' s * N' s)) (g := fun s => a' s * G' s * (b s * N s)) (by fun_prop) ⟨t, ?_⟩
    (by fun_prop) (by fun_prop) (fun s => ?_) s
  · rw [e1 t t1]; simp only [mul_ne_zero_iff] at t3 ⊢; tauto
  · have E := congrFun E s
    linear_combination (gd s * a s * G s * b' s * N' s) * E - gn s * N s * N' s * F s +
      II' s * R' s * D s * c * a s * b' s * N' s * e3 s - II s * R s * D' s * c' * a' s * b s * N s * e3' s
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}
theorem gl {v : Pl F} {χ : AddChar (Fv F v) Circle} {N : Mp n v χ} {𝔣 : Fam n v} {Λ : 𝔣.Lam} {𝒲 θ}
    (C : Ctx N 𝒲 Λ θ) {a b} (hG : IsGamma N 𝔣 𝒲 Λ a b) {f D m} {ρ : Fin m → 𝔣.Z → ℂ} {g}
    (hf : FlatSec N 𝔣 false f) (hM : IsIntertwiningExpansion N 𝔣 Λ false f D ρ g) {W} (hW : W ∈ 𝒲) (Φ) {z : 𝔣.Z} {c}
    (hc : ∀ s : ℂ, VectorSectionZeta N 𝔣 Λ false W Φ f (fun i => z i + s) = c) : ∃ X : ℝ, ∀ s : ℂ, s.re < -X →
      b (fun i => z i + s) * ∑ j, ρ j (fun i => z i + s) * VectorSectionZeta N 𝔣 Λ true W Φ (g j) (fun i => z i + s) =
        a (fun i => z i + s) * D (fun i => z i + s) * c := by
  obtain ⟨X, hX⟩ := E1.gamma_line C hG hf hM hW Φ hc
  obtain ⟨Y, hY⟩ := E1.far z (-1 / 2 + θ)
  refine ⟨max X Y, fun s hs => ?_⟩
  have ht : -(fun i => z i + s) ∈ shiftedOrthantTubeDomain _ θ := (hY s).2 (by linarith [le_max_right X Y])
  rw [← hX s (by linarith [le_max_left X Y]), whittakerLinearCombination_eq_sum, Zeta_sum C.h21 C.wm hW Φ _ fun l => by
    have := (C.fl.2.2.2.2.2.2 Λ C.jac).1 true _ _ ((hM.2.2.1 l).2.1 fun i => z i + s)
    exact ⟨this.1, this.2, fun W hW Φ => (C.za true W hW Φ _ (hM.2.2.1 l).2).1 _ ht⟩]
  rfl
end SymplecticTransfer.E8
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E8
open AdelicSymplecticBasics LocalZetaIntegrals LocalFactorsTheory
theorem exists_const_of_prod_eq_on_lines {ι : Type} [Fintype ι] {σ : ι → Type} [∀ v, Fintype (σ v)] {q : ι → ℝ} (hq : ∀ v, 1 < q v)
    {A B : ∀ v, (σ v → ℂ) → ℂ} (hA : ∀ v, Laurent (q v) (A v)) (hB : ∀ v, Laurent (q v) (B v))
    (h0 : ∀ v, NonzeroOnDiagonalLines (B v)) {Y : Set (∀ v, σ v → ℂ)} (hY : ∀ P : MvPolynomial (Σ v, σ v) ℂ,
      (∀ y ∈ Y, ∀ s : ℂ, MvPolynomial.eval (fun j => (q j.1 : ℂ) ^ (y j.1 j.2 + s)) P = 0) → P = 0)
    (h : ∀ y ∈ Y, ∀ s : ℂ, ∏ v, A v (fun i => y v i + s) = ∏ v, B v fun i => y v i + s) :
    ∃ c : ι → ℂ, (∀ v z, A v z = c v * B v z) ∧ ∏ v, c v = 1 := by
  choose P N hP using hA
  have hB' := hB
  choose Q N' hQ using hB'
  let π : ∀ v, MvPolynomial (σ v) ℂ := fun v => ∏ i, MvPolynomial.X i
  let u : ∀ v, (σ v → ℂ) → ℂ := fun v z => (∏ i, powerPoint (q v) z i) ^ N v * (∏ i, powerPoint (q v) z i) ^ N' v
  have u0 : ∀ v z, u v z ≠ 0 := fun v z => mul_ne_zero (prod_ne (hq v) z _) (prod_ne (hq v) z _)
  have hπ : ∀ v z, MvPolynomial.eval (powerPoint (q v) z) (π v) = ∏ i, powerPoint (q v) z i := fun v z => by simp [π]
  have ea : ∀ v z, MvPolynomial.eval (powerPoint (q v) z) (P v * π v ^ N' v) = A v z * u v z := fun v z => by
    rw [map_mul, map_pow, hπ, ← hP]; ring
  have eb : ∀ v z, MvPolynomial.eval (powerPoint (q v) z) (Q v * π v ^ N v) = B v z * u v z := fun v z => by
    rw [map_mul, map_pow, hπ, ← hQ]; ring
  obtain ⟨c, h1, h2⟩ := sepConst ι σ q hq (fun v => P v * π v ^ N' v) (fun v => Q v * π v ^ N v)
    (fun v e => by
      obtain ⟨s, hs⟩ := h0 v 0
      exact mul_ne_zero hs (u0 v _) (by rw [← eb, e, map_zero])) Y hY fun y hy =>
    (Set.countable_iUnion fun v => GlobalIntertwining.zeros_count (ldiff (hq v) (hB v) (y v))
      (Function.ne_iff.2 (h0 v (y v)))).mono fun s hs => by_contra fun hc => hs (by
        simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq] at hc
        refine ⟨fun v => A v (fun i => y v i + s) / B v fun i => y v i + s, fun v => ⟨_, _, rfl, ?_, ?_⟩, ?_⟩
        · rw [eb]; exact mul_ne_zero (hc v) (u0 v _)
        · rw [ea, eb, mul_div_mul_right _ _ (u0 v _)]
        · rw [Finset.prod_div_distrib, h y hy, div_self (Finset.prod_ne_zero_iff.2 fun v _ => hc v)])
  refine ⟨c, fun v z => mul_right_cancel₀ (u0 v z) ?_, h2⟩
  rw [← ea, h1 v, map_mul, MvPolynomial.eval_C, eb, mul_assoc]
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {σ σ' : Submodule ℂ (GA F S0 n → ℂ)} {𝒲 𝒲' : WMs S0 n}
structure Dat (n : ℕ) (v : Pf F S0) where
  f : Fam n v.1
  Λ : f.Lam
  a : f.Z → ℂ
  b : f.Z → ℂ
  a' : f.Z → ℂ
  b' : f.Z → ℂ
variable (M 𝒲 𝒲') in
def Dat.Ok {v : Pf F S0} (d : Dat n v) : Prop := d.f.Jac (ψ.loc v) d.Λ ∧ IsGamma (M v) d.f (𝒲 v) d.Λ d.a d.b ∧
  IsGamma (M v) d.f (𝒲' v) d.Λ d.a' d.b'
variable (ℒ 𝒲 𝒲') in
def Dat.A {v : Pf F S0} (d : Dat n v) (z : d.f.Z) : ℂ := d.a z * gD ℒ (𝒲 v) d.f z * (d.b' z * gN ℒ (𝒲' v) d.f z)
variable (ℒ 𝒲 𝒲') in
def Dat.B {v : Pf F S0} (d : Dat n v) (z : d.f.Z) : ℂ := d.a' z * gD ℒ (𝒲' v) d.f z * (d.b z * gN ℒ (𝒲 v) d.f z)
theorem Dat.Ok.lA {v : Pf F S0} {d : Dat n v} (h : d.Ok M 𝒲 𝒲') : Laurent (qv v.1) (d.A ℒ 𝒲 𝒲') :=
  (h.2.1.1.mul (SphericalLaurentFactors.lgD ℒ _ _)).mul (h.2.2.2.1.mul (SphericalLaurentFactors.lgN ℒ _ _))
theorem Dat.Ok.lB {v : Pf F S0} {d : Dat n v} (h : d.Ok M 𝒲 𝒲') : Laurent (qv v.1) (d.B ℒ 𝒲 𝒲') :=
  (h.2.2.1.mul (SphericalLaurentFactors.lgD ℒ _ _)).mul (h.2.1.2.1.mul (SphericalLaurentFactors.lgN ℒ _ _))
section
variable (P : TransferHypotheses₂ ψ m σ0 ℒ M) (I : InputsEis ψ m σ0 ℒ M C l ε) (L : LocAll ψ M)
  (hL : StLine ψ m σ0 M) (h1 : InT ψ m σ0 σ) (h2 : IsComp ψ m σ 𝒲) (h1' : InT ψ m σ0 σ')
  (h2' : IsComp ψ m σ' 𝒲')
include P h1 h2 h1' h2'
theorem Dat.Ok.nB {v : Pf F S0} {d : Dat n v} (h : d.Ok M 𝒲 𝒲') : NonzeroOnDiagonalLines (d.B ℒ 𝒲 𝒲') :=
  have hq := one_lt_residueCard₇ v.1
  nonzeroOnDiagonalLines_mul hq (h.2.2.1.mul (SphericalLaurentFactors.lgD ℒ _ _)) (h.2.1.2.1.mul (SphericalLaurentFactors.lgN ℒ _ _))
    (nonzeroOnDiagonalLines_mul hq h.2.2.1 (SphericalLaurentFactors.lgD ℒ _ _) h.2.2.2.2.1 (SphericalLaurentFactors.basic P.2.2.2 h1' h2' _).2.2)
    (nonzeroOnDiagonalLines_mul hq h.2.1.2.1 (SphericalLaurentFactors.lgN ℒ _ _) h.2.1.2.2.2.1 (SphericalLaurentFactors.basic P.2.2.2 h1 h2 _).2.1)
include I hL in
theorem transfer {v : Pf F S0} {d e : Dat n v} (hd : d.Ok M 𝒲 𝒲') (he : e.Ok M 𝒲 𝒲') {z z'}
    (h0 : d.f.FamilyWhittakerModel (ψ.loc v) z ⊓ e.f.FamilyWhittakerModel (ψ.loc v) z' ≠ ⊥) {c : ℂ} (h : ∀ z, e.A ℒ 𝒲 𝒲' z = c * e.B ℒ 𝒲 𝒲' z)
    (s : ℂ) : d.A ℒ 𝒲 𝒲' (fun i => z i + s) = c * d.B ℒ 𝒲 𝒲' fun i => z i + s := by
  have hq := one_lt_residueCard₇ v.1
  refine E1.cancel1 (ldiff hq (he.lB (ℒ := ℒ)) z') (he.nB P h1 h2 h1' h2' z') (ldiff hq hd.lA z)
    ((ldiff hq hd.lB z).const_mul c) (fun s => ?_) s
  have e1 := hL σ 𝒲 h1 h2 v _ _ z z' _ _ _ _ _ _ h0 hd.1 he.1 hd.2.1 he.2.1 s
  have e2 := hL σ' 𝒲' h1' h2' v _ _ z z' _ _ _ _ _ _ h0 hd.1 he.1 hd.2.2 he.2.2 s
  have e3 := I.gam σ 𝒲 h1 h2 v _ _ z z' h0 s
  have e4 := I.gam σ' 𝒲' h1' h2' v _ _ z z' h0 s
  have e5 := h fun i => z' i + s
  have k : e.B ℒ 𝒲 𝒲' (fun i => z' i + s) * d.A ℒ 𝒲 𝒲' (fun i => z i + s) =
      e.A ℒ 𝒲 𝒲' (fun i => z' i + s) * d.B ℒ 𝒲 𝒲' (fun i => z i + s) := by
    have := congrArg₂ (· * ·) (congrArg₂ (· * ·) e1 e2.symm) (congrArg₂ (· * ·) e3.symm e4)
    simp only [Dat.A, Dat.B]
    linear_combination this
  rw [k, e5]; ring
include I hL in
theorem uniq {v : Pf F S0} {d e : Dat n v} (hd : d.Ok M 𝒲 𝒲') (he : e.Ok M 𝒲 𝒲') {z z'}
    (h0 : d.f.FamilyWhittakerModel (ψ.loc v) z ⊓ e.f.FamilyWhittakerModel (ψ.loc v) z' ≠ ⊥) {c c' : ℂ} (h : ∀ z, e.A ℒ 𝒲 𝒲' z = c * e.B ℒ 𝒲 𝒲' z)
    (h' : ∀ z, d.A ℒ 𝒲 𝒲' z = c' * d.B ℒ 𝒲 𝒲' z) : c = c' := by
  obtain ⟨s, hs⟩ := hd.nB P h1 h2 h1' h2' z
  exact mul_right_cancel₀ hs ((transfer P I hL h1 h2 h1' h2' hd he h0 h s).symm.trans (h' _))
include I in
theorem sep (h31 : CuspidalParameterDensity ψ l) (h32 : GammaRatioProductOne ψ m σ0 ℒ M l) (S : Finset (Pf F S0))
    (hS : ∀ v ∉ S, OddUnram v.1 (ψ.loc v) ∧ (∃ W ∈ 𝒲 v, IsNormalizedSphericalSp W) ∧ ∃ W ∈ 𝒲' v, IsNormalizedSphericalSp W)
    (d : ∀ v, Dat n v) (hd : ∀ v, (d v).Ok M 𝒲 𝒲' ∧ (d v).f.IsSupercuspidalFamily₂) (hu : ∃ u ∈ S, (d u).f.β.r = 1) :
    ∃ c : Pf F S0 → ℂ, (∀ v ∈ S, ∀ z, (d v).A ℒ 𝒲 𝒲' z = c v * (d v).B ℒ 𝒲 𝒲' z) ∧ ∏ v ∈ S, c v = 1 := by
  classical
  obtain ⟨u, hu, hu'⟩ := hu
  obtain ⟨c, e1, e2⟩ := exists_const_of_prod_eq_on_lines (ι := S) (fun v => one_lt_residueCard₇ v.1.1) (fun v => (hd v).1.lA (ℒ := ℒ))
    (fun v => (hd v).1.lB (ℒ := ℒ)) (fun v => (hd v).1.nB P h1 h2 h1' h2')
    (h31 S (fun v => (d v).f) (fun v hv => (hS v hv).1) (fun v => (hd v).2) ⟨⟨u, hu⟩, hu'⟩) (by
      rintro y ⟨ρ, 𝒰, hρ, h𝒰, hy, hs⟩ s
      have : ∀ v, ∃ t : Σ e : Dat n v, e.f.Z, 𝒰 v ≤ t.1.f.FamilyWhittakerModel (ψ.loc v) t.2 ∧
          (∀ h : v ∈ S, t = ⟨d v, y ⟨v, h⟩⟩) ∧ (v ∉ S → t.1.f.Unr) := fun v => by
        by_cases hv : v ∈ S
        · exact ⟨⟨d v, y ⟨v, hv⟩⟩, hy ⟨v, hv⟩, fun _ => rfl, fun h => absurd hv h⟩
        · obtain ⟨W, hW, w1, w2⟩ := hs v hv
          obtain ⟨𝔤, g, z, hz⟩ := (I.loc v).2.2.2.1.2.1 _ (h𝒰.1 v).1
            ⟨W, hW, fun e => by simp [e] at w1, w2⟩
          exact ⟨⟨⟨𝔤, 0, 0, 0, 0, 0⟩, z⟩, (I.loc v).2.2.1 _ _ _ (h𝒰.1 v).1 (h𝒰.1 v).2 hz,
            fun h => absurd h hv, fun _ => g⟩
      choose t t1 t2 t3 using this
      have ok : ∀ v ∈ S, (t v).1.Ok M 𝒲 𝒲' := fun v hv => by rw [t2 v hv]; exact (hd v).1
      have : ∏ v ∈ S, (t v).1.A ℒ 𝒲 𝒲' (fun i => (t v).2 i + s) = ∏ v ∈ S, (t v).1.B ℒ 𝒲 𝒲' (fun i => (t v).2 i + s) :=
        h32 σ 𝒲 σ' 𝒲' ρ 𝒰 h1 h2 h1' h2' hρ h𝒰 ⟨fun v => (t v).1.f, fun v => (t v).2, t1⟩ S
          (fun v hv => ⟨⟨(hS v hv).1, t3 v hv⟩, hs v hv, (hS v hv).2.1⟩)
          (fun v hv => ⟨⟨(hS v hv).1, t3 v hv⟩, hs v hv, (hS v hv).2.2⟩) (fun v => (t v).1.Λ) (fun v => (t v).1.a)
          (fun v => (t v).1.b) (fun v => (t v).1.a') (fun v => (t v).1.b') ok s
      rw [← Finset.prod_coe_sort, ← Finset.prod_coe_sort S] at this
      convert this using 2 with v _ v <;> rw [t2 v v.2])
  refine ⟨fun v => if h : v ∈ S then c ⟨v, h⟩ else 1, fun v hv z => ?_, ?_⟩
  · simp only [dif_pos hv]; exact e1 ⟨v, hv⟩ z
  · rw [← Finset.prod_coe_sort, ← e2]; exact Finset.prod_congr rfl fun v _ => dif_pos v.2
end
end SymplecticTransfer.E8
end
end
