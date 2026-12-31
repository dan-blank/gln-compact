module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations
public import AbcConjecture.Foundations.WittJets.Definitions.LimitStructures

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials
open MvPolynomial

abbrev constDepth (d n : ℕ) : Fin d → ℕ := fun _ => n

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def xo (v : Fin 3) (e : ℕ) : Pt p (Fin 2) (O K (constDepth 3 (m + 1))) :=
  ![sig v e (uni p (constDepth 3 (m + 1)) K) 0, sig v e (uni p (constDepth 3 (m + 1)) K) 1]

def u0 : Var (constDepth 3 (m + 1)) := ⟨(1, 0), Nat.succ_pos m⟩

def ordGe (s : ℝ) : Submodule K (O K (constDepth 3 (m + 1))) := restrictSupport K {a | s ≤ (a (u0 m) : ℝ) / (p : ℝ) ^ m}

def valGe (v : Fin 3) (e : ℕ) (g : ℝ) : Submodule K (O K (constDepth 2 (m + 1))) :=
  ⨅ I : Mon (constDepth 2 (m + 1)), (ordGe p K m (g - (e + m + 1) * deg p 1 I)).comap
    ((ev K _ (xo p K m v e)).toLinearMap ∘ₗ D p K I)

def PolynomialClass (r : ℕ) (l T s : ℝ) : Submodule K (O K (constDepth 2 (m + 1))) :=
  (⨅ i : Fin 2, weightedDegreeLE p _ K (towerIndicator {i}) (T * (l + s))) ⊓
    ⨅ (v : Fin 3) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), valGe p K m v e (T * ((e - 1) * l - s * e))

def PolyClassMulDegLe (r : ℕ) (l T s δ : ℝ) : Submodule K (O K (constDepth 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ PolynomialClass p K m r l T s, ∃ A ∈ weightedDegreeLE p _ K 1 δ, x = P * A}

variable {p K m} {r : ℕ} {l T T' s s' δ δ' : ℝ} {P P' : O K (constDepth 2 (m + 1))}

theorem mem_valGe {v : Fin 3} {e : ℕ} {g : ℝ} : P ∈ valGe p K m v e g ↔
    ∀ I, ev K _ (xo p K m v e) (D p K I P) ∈ ordGe p K m (g - (e + m + 1) * deg p 1 I) := by
  simp [valGe, Submodule.mem_iInf]

theorem mem_polynomialClass : P ∈ PolynomialClass p K m r l T s ↔ (∀ i : Fin 2, P ∈ weightedDegreeLE p _ K (towerIndicator {i}) (T * (l + s))) ∧
    ∀ (v : Fin 3) (e : ℕ), 1 ≤ e → e ≤ r → P ∈ valGe p K m v e (T * ((e - 1) * l - s * e)) := by
  simp [PolynomialClass, Submodule.mem_iInf]

omit [Fact p.Prime] in
private theorem mem_ordGe {Q : O K (constDepth 3 (m + 1))} :
    Q ∈ ordGe p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (u0 m) : ℝ) / (p : ℝ) ^ m := Iff.rfl

omit [Fact p.Prime] in
private theorem ordGe_mono {Q : O K (constDepth 3 (m + 1))} (h : Q ∈ ordGe p K m s) (hs : s' ≤ s) :
    Q ∈ ordGe p K m s' :=
  mem_ordGe.2 fun a ha => hs.trans (mem_ordGe.1 h a ha)

private theorem dLe_mono {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : O K dep}
    (h : Q ∈ weightedDegreeLE p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ weightedDegreeLE p dep K ω γ' :=
  mem_dLe.2 fun a ha => (mem_dLe.1 h a ha).trans hγ

private theorem deg_one_nonneg {ι : Type} {dep : ι → ℕ} (a : Mon dep) : 0 ≤ deg p 1 a :=
  deg_nonneg (fun _ => zero_le_one) a

private theorem valGe_mono {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ valGe p K m v e g) (hg : g' ≤ g) :
    P ∈ valGe p K m v e g' :=
  mem_valGe.2 fun I => ordGe_mono (mem_valGe.1 h I) (by linarith)

theorem valGe_D {v : Fin 3} {e : ℕ} {g : ℝ} (h : P ∈ valGe p K m v e g) (I : Mon (constDepth 2 (m + 1))) :
    D p K I P ∈ valGe p K m v e (g - (e + m + 1) * deg p 1 I) := by
  refine mem_valGe.2 fun J => ?_
  rw [← Module.End.mul_apply, D_comp, LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ (ordGe_mono (mem_valGe.1 h L) (le_of_eq ?_))
  have htw : tw p L = tw p J + tw p I := by simpa using hL
  have hdeg : deg p 1 L = deg p 1 J + deg p 1 I := by
    simp only [deg_eq_tw, htw, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [hdeg]; ring

theorem D_mem_polynomialClass_succ (h : P ∈ PolynomialClass p K m r l T s) {I : Mon (constDepth 2 (m + 1))} (hI : 2 * (m + 1) * deg p 1 I ≤ T) :
    D p K I P ∈ PolynomialClass p K m r l T (s + 1) := by
  obtain ⟨hd, hv⟩ := mem_polynomialClass.1 h
  have hI0 : 0 ≤ deg p 1 I := deg_one_nonneg I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  refine mem_polynomialClass.2 ⟨fun i => dLe_mono (D_dLe I (hd i)) ?_, fun v e he her => valGe_mono (valGe_D (hv v e he her) I) ?_⟩
  · have : 0 ≤ deg p (towerIndicator {i}) I := deg_nonneg (fun l => by unfold towerIndicator; split_ifs <;> norm_num) I
    linarith
  · have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2 * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) * deg p 1 I ≤ 2 * (m + 1) * e * deg p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * deg p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    linarith

theorem polynomialClass_le_weightedDegreeLE : PolynomialClass p K m r l T s ≤ weightedDegreeLE p _ K 1 (2 * (T * (l + s))) := by
  intro P h
  obtain ⟨hd, -⟩ := mem_polynomialClass.1 h
  refine mem_dLe.2 fun a ha => ?_
  have hsum : deg p 1 a = deg p (towerIndicator {0}) a + deg p (towerIndicator {1}) a := by
    simp [deg_eq_tw, towerIndicator, Fin.sum_univ_two]
  have h0 := mem_dLe.1 (hd 0) a ha
  have h1 := mem_dLe.1 (hd 1) a ha
  linarith

variable (p m) in
private def wPar (v : Var (constDepth 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2

omit [Fact p.Prime] in
private theorem uni_isobaric_param (σ : ℤ) (t : Fin 3) :
    WittJetsTheory.ComponentsInFiltration (WittJetsTheory.filLe K fun v => σ * wPar p m v) (if t = 1 then 0 else σ) m (uni p (constDepth 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < constDepth 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : Var (constDepth 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (uni p (constDepth 3 (m + 1)) K t).coeff j = X w := by
    rw [uni, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * wPar p m w := by
    by_cases ht : t = 1 <;> simp [wPar, w, ht]
  rw [hc, hw]
  exact WittJetsTheory.X_mem_filLe (R := K) (fun v => σ * wPar p m v) w

private theorem inI_filLe_xo (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    WittJetsTheory.ComponentsInFiltration (WittJetsTheory.filLe K fun v => σ * wPar p m v) σ m (xo p K m v e i) := by
  have h0 := uni_isobaric_param (p := p) (K := K) (m := m) σ 0
  have h1 := uni_isobaric_param (p := p) (K := K) (m := m) σ 1
  have h2 := uni_isobaric_param (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hl := ((h1.pow e).mul h2).of_eq (δ := σ) (by ring)
  have hsub := hl.add h0.neg
  rw [← sub_eq_add_neg] at hsub
  fin_cases v <;> fin_cases i
  exacts [hl, h0, h0, hl, hsub, h0]

private theorem weight_eval_genericPoint_monomial {v : Fin 3} {e : ℕ} {a : Mon (constDepth 2 (m + 1))} {c : K}
    {b : Mon (constDepth 3 (m + 1))} (hb : b ∈ (ev K _ (xo p K m v e) (monomial a c)).support) :
    Finsupp.weight (wPar p m) b = ∑ i, (tw p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (wPar p m) b ≤ σ * ∑ i, (tw p a i : ℤ) := by
    intro σ
    have hev : ev K _ (xo p K m v e) (monomial a c) ∈
        (WittJetsTheory.filLe K fun v => σ * wPar p m v).F (σ * ∑ i, (tw p a i : ℤ)) := by
      refine ev_mem_fil (K := K) (dep := constDepth 2 (m + 1)) (WittJetsTheory.filLe K fun v => σ * wPar p m v) (WittJetsTheory.filLe_mono _)
        (fun c => ?_) (z := xo p K m v e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WittJetsTheory.C_mem_filLe _ c
      · exact inI_filLe_xo σ v e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WittJetsTheory.mem_filLe.1 hev b hb
    have hσ : Finsupp.weight (fun v => σ * wPar p m v) b = σ * Finsupp.weight (wPar p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith

private theorem deg_of_mem_ev_D {v : Fin 3} {e : ℕ} {I : Mon (constDepth 2 (m + 1))} {b : Mon (constDepth 3 (m + 1))}
    (hb : b ∈ (ev K _ (xo p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, deg p 1 a = (Finsupp.weight (wPar p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + deg p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, htw⟩ := tw_D ha'
  refine ⟨a, ha, ?_⟩
  rw [weight_eval_genericPoint_monomial hb']
  simp only [deg_eq_tw, htw, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring

private theorem valGe_part {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ valGe p K m v e g)
    (hP : ∀ a ∈ P.support, deg p 1 a = γ) (hP' : ∀ a ∈ P'.support, deg p 1 a ≠ γ) : P ∈ valGe p K m v e g := by
  refine mem_valGe.2 fun I => mem_ordGe.2 fun b hb => mem_ordGe.1 (mem_valGe.1 h I) b ?_
  have hb' : b ∉ (ev K _ (xo p K m v e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := deg_of_mem_ev_D hb
    obtain ⟨a', ha', hd'⟩ := deg_of_mem_ev_D hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb

theorem exists_isobaric_mem_polynomialClass (h : P ∈ PolynomialClass p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ PolynomialClass p K m r l T s ∧ P₁ ∈ dEq p _ K 1 γ := by
  classical
  obtain ⟨hd, hv⟩ := mem_polynomialClass.1 h
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * dv p v) (deg p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if deg p 1 a = deg p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, deg p 1 a = deg p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have hrest : ∀ a ∈ (P - P₁).support, deg p 1 a ≠ deg p 1 a₀ := fun a ha hdeg => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hdeg, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, deg p 1 a₀, fun hz => ?_, mem_polynomialClass.2 ⟨fun i => ?_, fun v e he her => ?_⟩,
    mem_dEq.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  · exact mem_dLe.2 fun a ha => mem_dLe.1 (hd i) a (hsupp a ha).2
  · refine valGe_part (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hrest
    rw [add_sub_cancel]
    exact hv v e he her

end AbcFoundations.WittJets.WittPolynomials
