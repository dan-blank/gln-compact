import Mathlib
import ZilberPink.Modular.ModularTorusCounting.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.MixedModularTorusCount.PilaWilkieClassClosure

noncomputable section

open Filter Topology ZilberPinkModular.F ZilberPinkModular.MixedModularTorusCount

theorem ev_ge_one' : ∀ᶠ m in Hy, 1 ≤ m :=
  Filter.Eventually.filter_mono (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop)
    (eventually_ge_atTop 1)

theorem log_sq_le' (η : ℝ) (hη : 0 < η) (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ (4 / η ^ 2) * x ^ η := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ x ^ (η / 2) / (η / 2) :=
    Real.log_le_rpow_div (by linarith) (by linarith)
  have h2 : (x ^ (η / 2)) ^ 2 = x ^ η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  have hη' : η ≠ 0 := hη.ne'
  calc Real.log x ^ 2 ≤ (x ^ (η / 2) / (η / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = (4 / η ^ 2) * (x ^ (η / 2)) ^ 2 := by
      field_simp
      ring
    _ = _ := by rw [h2]

theorem Lg_nonneg_seq (T : ℕ → ℝ) (m : ℕ) : 0 ≤ LogSquaredSeq T m := by
  unfold LogSquaredSeq
  positivity

section Clo

variable {N ℓ : ℕ} {T : ℕ → ℝ} {S : Seq N ℓ}

theorem inF_congr' {f g : ℕ → X N ℓ → ℂ} (h : InF T S f) (e : f = g) : InF T S g := e ▸ h

theorem inF_one' (h1e : F1e) (hT : Tendsto T Hy atTop) : InF T S (fun _ _ => (1 : ℂ)) :=
  (h1e N ℓ T hT S).1

theorem inF_coord' (h1e : F1e) (hT : Tendsto T Hy atTop) (i : Fin N) :
    InF T S (fun _ x => x.1 i) :=
  (h1e N ℓ T hT S).2 i

theorem inF_smul' (h1c : F1c) (hT : Tendsto T Hy atTop) (a : ℕ → ℂ) {f : ℕ → X N ℓ → ℂ}
    (hf : InF T S f) : InF T S (fun m x => a m * f m x) := h1c N ℓ T hT S a f hf

theorem inF_const' (h1c : F1c) (h1e : F1e) (hT : Tendsto T Hy atTop) (a : ℕ → ℂ) :
    InF T S (fun m _ => a m) :=
  inF_congr' (inF_smul' h1c hT a (inF_one' h1e hT)) (by funext m x; simp)

theorem inF_add' (h1a : F1a) (hT : Tendsto T Hy atTop) {f g : ℕ → X N ℓ → ℂ} (hf : InF T S f)
    (hg : InF T S g) : InF T S (fun m x => f m x + g m x) := h1a N ℓ T hT S f g hf hg

theorem inF_mul' (h1b : F1b) (hT : Tendsto T Hy atTop) {f g : ℕ → X N ℓ → ℂ} (hf : InF T S f)
    (hg : InF T S g) : InF T S (fun m x => f m x * g m x) := h1b N ℓ T hT S f g hf hg

theorem inF_sum' (h1a : F1a) (h1c : F1c) (h1e : F1e) (hT : Tendsto T Hy atTop) {ι : Type}
    (s : Finset ι) (f : ι → ℕ → X N ℓ → ℂ) (hf : ∀ i ∈ s, InF T S (f i)) :
    InF T S (fun m x => ∑ i ∈ s, f i m x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact inF_congr' (inF_const' h1c h1e hT (fun _ => 0)) (by funext m x; simp)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact inF_congr' (inF_add' h1a hT h1 h2) (by funext m x; rw [Finset.sum_insert ha])

theorem inF_prod' (h1b : F1b) (h1e : F1e) (hT : Tendsto T Hy atTop) {ι : Type}
    (s : Finset ι) (f : ι → ℕ → X N ℓ → ℂ) (hf : ∀ i ∈ s, InF T S (f i)) :
    InF T S (fun m x => ∏ i ∈ s, f i m x) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    exact inF_congr' (inF_one' h1e hT) (by funext m x; simp)
  · intro a s ha ih hf
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact inF_congr' (inF_mul' h1b hT h1 h2) (by funext m x; rw [Finset.prod_insert ha])

theorem inF_pow' (h1b : F1b) (h1e : F1e) (hT : Tendsto T Hy atTop) {f : ℕ → X N ℓ → ℂ}
    (hf : InF T S f) (k : ℕ) : InF T S (fun m x => f m x ^ k) := by
  induction k with
  | zero => exact inF_congr' (inF_one' h1e hT) (by funext m x; simp)
  | succ k ih => exact inF_congr' (inF_mul' h1b hT ih hf) (by funext m x; ring)

theorem inF_mvPolynomial_eval (h1a : F1a) (h1b : F1b) (h1c : F1c) (h1e : F1e)
    (hT : Tendsto T Hy atTop) {K : Type} [Fintype K] (a : K → ℕ → X N ℓ → ℂ)
    (ha : ∀ k, InF T S (a k)) (Q : ℕ → MvPolynomial K ℂ) (δ : ℕ)
    (hQ : ∀ m, (Q m).totalDegree ≤ δ) :
    InF T S (fun m x => MvPolynomial.eval (fun k => a k m x) (Q m)) := by
  classical
  let A : Finset (K →₀ ℕ) := Finset.univ.image
    (fun α : K → Fin (δ + 1) => Finsupp.equivFunOnFinite.symm (fun k => (α k : ℕ)))
  have hsub : ∀ m, (Q m).support ⊆ A := by
    intro m d hd
    have h1 := MvPolynomial.le_totalDegree hd
    have hk : ∀ k, d k ≤ δ := by
      intro k
      by_cases hk : k ∈ d.support
      · calc d k ≤ ∑ i ∈ d.support, d i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk
          _ = d.sum (fun _ e => e) := rfl
          _ ≤ δ := h1.trans (hQ m)
      · rw [Finsupp.notMem_support_iff.mp hk]
        exact Nat.zero_le _
    refine Finset.mem_image.mpr ⟨fun k => ⟨d k, Nat.lt_succ_of_le (hk k)⟩, Finset.mem_univ _, ?_⟩
    ext k
    simp
  have e : (fun m x => MvPolynomial.eval (fun k => a k m x) (Q m)) =
      fun m x => ∑ d ∈ A, (Q m).coeff d * ∏ k, a k m x ^ d k := by
    funext m x
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_subset (hsub m) ?_
    intro d _ hd
    rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
  rw [e]
  refine inF_sum' h1a h1c h1e hT A _ fun d _ => ?_
  exact inF_smul' h1c hT (fun m => (Q m).coeff d)
    (inF_prod' h1b h1e hT Finset.univ _ fun k _ => inF_pow' h1b h1e hT (ha k) (d k))

end Clo

def EisensteinE4OfQ : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (ModularForm.E₄ : UpperHalfPlane → ℂ)

def DqG : ℂ → ℂ := UpperHalfPlane.cuspFunction 1 (CuspForm.discriminant : UpperHalfPlane → ℂ)

section LinAlg

variable {n s' ℓ : ℕ} (μ : Fin s' → Fin n → ℚ) (μ' : Fin ℓ → Fin n → ℚ) (κ : Fin n → Fin s' → ℚ)
  (κ' : Fin n → Fin ℓ → ℚ)

theorem basis_decomposition_apply
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (j l : Fin n) :
    ∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l = if l = j then 1 else 0 := by
  have := congrFun (hdec j) l
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [← this, Pi.single_apply]

theorem coordinate_decomposition_complex
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i)
    (z : Fin n → ℂ) (j : Fin n) :
    ∑ i, (κ j i : ℂ) * ∑ l, (μ i l : ℂ) * z l + ∑ i, (κ' j i : ℂ) * ∑ l, (μ' i l : ℂ) * z l =
      z j := by
  have h1 : ∀ l, ((∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l : ℚ) : ℂ) =
      if l = j then 1 else 0 := by
    intro l
    rw [basis_decomposition_apply μ μ' κ κ' hdec j l]
    split_ifs <;> simp
  have h2 : z j = ∑ l, ((∑ i, κ j i * μ i l + ∑ i, κ' j i * μ' i l : ℚ) : ℂ) * z l := by
    simp_rw [h1]
    simp
  rw [h2]
  simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring

end LinAlg

abbrev IxG (c c' s' ℓ : ℕ) : Type := Dta c c' ⊕ Fin s' ⊕ Fin ℓ

def normalizedCellCoordinate {n k c c' s' ℓ : ℕ} (T : ℕ → ℝ) (g : ℕ → X (n + k) 0 → Dta c c' → ℤ)
    (μ : Fin s' → Fin (n + k) → ℚ) (μ' : Fin ℓ → Fin (n + k) → ℚ) :
    IxG c c' s' ℓ → ℕ → X (n + k) 0 → ℂ
  | Sum.inl e, m, x => ((g m x e : ℤ) : ℂ) / ((T m : ℝ) : ℂ)
  | Sum.inr (Sum.inl i), _, x => ∑ j, ((μ i j : ℚ) : ℂ) * x.1 j
  | Sum.inr (Sum.inr l), m, x => (∑ j, ((μ' l j : ℚ) : ℂ) * x.1 j) / ((T m : ℝ) : ℂ)

abbrev GeneratorIndex₅ {n k : ℕ} (c c' : ℕ) (Gs : Finset (MvPolynomial (Kap n k) ℂ)) : Type :=
  Dta c c' ⊕ {F // F ∈ Gs} ⊕ Fin c ⊕ Fin c'

structure FrameConstructionData (n k c c' : ℕ) where
  pr : Fin c → Fin n × Fin n
  Gs : Finset (MvPolynomial (Kap n k) ℂ)
  T : ℕ → ℝ
  a : ℕ → Fin c' → Fin k → ℤ
  g : ℕ → X (n + k) 0 → Dta c c' → ℤ
  sq : Fin (n + k) → ℚ
  s' : ℕ
  ℓ : ℕ
  μ : Fin s' → Fin (n + k) → ℚ
  μ' : Fin ℓ → Fin (n + k) → ℚ
  κ : Fin (n + k) → Fin s' → ℚ
  κ' : Fin (n + k) → Fin ℓ → ℚ
  x0 : ℕ → X (n + k) 0
  Pm : Dta c c' → ℕ → MvPolynomial (Dta c c') ℂ

namespace FrameConstructionData

variable {n k c c' : ℕ} (cd : FrameConstructionData n k c c')

def FrameCoordinateCount : ℕ := Fintype.card (IxG c c' cd.s' cd.ℓ)

def sx : IxG c c' cd.s' cd.ℓ ≃ Fin cd.FrameCoordinateCount := Fintype.equivFin _

def ph : IxG c c' cd.s' cd.ℓ → ℕ → X (n + k) 0 → ℂ := normalizedCellCoordinate cd.T cd.g cd.μ cd.μ'

def tc (y : X cd.FrameCoordinateCount cd.ℓ) (p : IxG c c' cd.s' cd.ℓ) : ℂ := y.1 (cd.sx p)

def frameCoordAtPoint (m : ℕ) (x : X (n + k) 0) (p : IxG c c' cd.s' cd.ℓ) : ℂ :=
  cd.ph p m x - cd.ph p m (cd.x0 m)

def LinearFormValues (x : X (n + k) 0) : Fin cd.ℓ → ℂ := fun l => ∑ j, ((cd.μ' l j : ℚ) : ℂ) * x.1 j

def emb (m : ℕ) (x : X (n + k) 0) : X cd.FrameCoordinateCount cd.ℓ :=
  (fun q => cd.frameCoordAtPoint m x (cd.sx.symm q), cd.LinearFormValues x)

def g0 (m : ℕ) (e : Dta c c') : ℤ := cd.g m (cd.x0 m) e

def dOf (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) (e : Dta c c') : ℂ :=
  ((cd.g0 m e : ℤ) : ℂ) + ((cd.T m : ℝ) : ℂ) * cd.tc y (Sum.inl e)

def z0 (m : ℕ) : Fin (n + k) → ℂ := (cd.x0 m).1

def u0 (m : ℕ) (i : Fin cd.s') : ℂ := ∑ j, ((cd.μ i j : ℚ) : ℂ) * cd.z0 m j

def E0 (m : ℕ) : Fin cd.ℓ → ℂ := cd.LinearFormValues (cd.x0 m)

def zetaConstantTerm (m : ℕ) (j : Fin (n + k)) : ℂ := ∑ i, ((cd.κ j i : ℚ) : ℂ) * cd.u0 m i

def LfF (j : Fin (n + k)) : (Fin cd.FrameCoordinateCount → ℂ) →ₗ[ℂ] ℂ where
  toFun t := ∑ i, ((cd.κ j i : ℚ) : ℂ) * t (cd.sx (Sum.inr (Sum.inl i)))
  map_add' t t' := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a t := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

def zl (j : Fin (n + k)) : X cd.FrameCoordinateCount cd.ℓ →ₗ[ℂ] ℂ where
  toFun y := cd.LfF j y.1 + ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i
  map_add' y y' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' a y := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum, mul_add]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

def zeta (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) : Fin (n + k) → ℂ := fun j => cd.zetaConstantTerm m j + cd.zl j y

def zetaFlat₂ (m : ℕ) (t : Fin cd.FrameCoordinateCount → ℂ) (j : Fin (n + k)) : ℂ :=
  cd.zetaConstantTerm m j + cd.LfF j t + ∑ i, ((cd.κ' j i : ℚ) : ℂ) *
    (cd.E0 m i + ((cd.T m : ℝ) : ℂ) * t (cd.sx (Sum.inr (Sum.inr i))))

def hlin (m : ℕ) : X cd.FrameCoordinateCount cd.ℓ →ₗ[ℂ] (Fin cd.ℓ → ℂ) where
  toFun y := fun l => y.2 l - ((cd.T m : ℝ) : ℂ) * y.1 (cd.sx (Sum.inr (Sum.inr l)))
  map_add' y y' := by
    funext l
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring
  map_smul' a y := by
    funext l
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def qParameterAt (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) (i : Fin n) : ℂ := ee (cd.zeta m y (Fin.castAdd k i))

def TorusExpCoordinate (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) (j : Fin k) : ℂ :=
  ee (((cd.sq (Fin.natAdd n j) : ℚ) : ℂ) * cd.zeta m y (Fin.natAdd n j))

def fac (D : ℕ) (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) : Kap n k → ℕ → ℂ
  | Sum.inl i, e => (EisensteinE4OfQ (cd.qParameterAt m y i) ^ 3) ^ e * DqG (cd.qParameterAt m y i) ^ (D - e)
  | Sum.inr j, e => cd.TorusExpCoordinate m y j ^ (if cd.sq (Fin.natAdd n j) = 1 then e else D - e)

def modGen (F : MvPolynomial (Kap n k) ℂ) (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) : ℂ :=
  ∑ d ∈ F.support, F.coeff d * ∏ v, cd.fac F.totalDegree m y v (d v)

def fG : GeneratorIndex₅ c c' cd.Gs → ℕ → X cd.FrameCoordinateCount cd.ℓ → ℂ
  | Sum.inl e, m, y => MvPolynomial.eval (cd.dOf m y) (cd.Pm e m)
  | Sum.inr (Sum.inl F), m, y => cd.modGen F.1 m y
  | Sum.inr (Sum.inr (Sum.inl e)), m, y =>
      cd.dOf m y (Sum.inl (e, 0, 0)) * cd.zetaFlat₂ m y.1 (Fin.castAdd k (cd.pr e).1) +
        cd.dOf m y (Sum.inl (e, 0, 1)) - cd.zetaFlat₂ m y.1 (Fin.castAdd k (cd.pr e).2) *
          (cd.dOf m y (Sum.inl (e, 1, 0)) * cd.zetaFlat₂ m y.1 (Fin.castAdd k (cd.pr e).1) +
            cd.dOf m y (Sum.inl (e, 1, 1)))
  | Sum.inr (Sum.inr (Sum.inr l)), m, y =>
      ∑ j, ((cd.a m l j : ℤ) : ℂ) * cd.zetaFlat₂ m y.1 (Fin.natAdd n j) - cd.dOf m y (Sum.inr l)

def Fr : Frm (modelG cd.pr cd.Gs cd.T cd.a) where
  Nt := cd.FrameCoordinateCount
  ℓ := cd.ℓ
  ℓ1 := cd.ℓ
  na := Fintype.card (GeneratorIndex₅ c c' cd.Gs)
  emb := cd.emb
  gOf := cd.dOf
  zeta := cd.zeta
  f := fun q => cd.fG ((Fintype.equivFin (GeneratorIndex₅ c c' cd.Gs)).symm q)
  h := cd.hlin
  eg := fun e => cd.sx (Sum.inl e)
  g0 := cd.g0
  Mp := cd.μ'

theorem frameCoord_emb (m : ℕ) (x : X (n + k) 0) (p : IxG c c' cd.s' cd.ℓ) :
    cd.tc (cd.emb m x) p = cd.frameCoordAtPoint m x p := by
  simp [tc, emb]

theorem ofReal_T_ne_zero (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) : ((cd.T m : ℝ) : ℂ) ≠ 0 := by
  have := hT m
  exact_mod_cast (show cd.T m ≠ 0 by linarith)

theorem dOf_emb (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) :
    cd.dOf m (cd.emb m x) = cZ (cd.g m x) := by
  funext e
  have hT0 := cd.ofReal_T_ne_zero hT m
  simp only [dOf, frameCoord_emb, frameCoordAtPoint, ph, normalizedCellCoordinate, g0, cZ]
  field_simp
  ring

theorem u_emb (m : ℕ) (x : X (n + k) 0) (i : Fin cd.s') :
    cd.u0 m i + cd.tc (cd.emb m x) (Sum.inr (Sum.inl i)) = ∑ l, ((cd.μ i l : ℚ) : ℂ) * x.1 l := by
  rw [frameCoord_emb]
  simp only [frameCoordAtPoint, ph, normalizedCellCoordinate, u0, z0]
  ring

theorem E_emb (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) (l : Fin cd.ℓ) :
    cd.E0 m l + ((cd.T m : ℝ) : ℂ) * cd.tc (cd.emb m x) (Sum.inr (Sum.inr l)) = cd.LinearFormValues x l := by
  have hT0 := cd.ofReal_T_ne_zero hT m
  rw [frameCoord_emb]
  simp only [frameCoordAtPoint, ph, normalizedCellCoordinate, E0, LinearFormValues]
  field_simp
  ring

theorem zl_apply_eq_sum_add_sum (j : Fin (n + k)) (y : X cd.FrameCoordinateCount cd.ℓ) :
    cd.zl j y = ∑ i, ((cd.κ j i : ℚ) : ℂ) * cd.tc y (Sum.inr (Sum.inl i)) +
      ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := rfl

theorem zeta_eq2 (m : ℕ) (y : X cd.FrameCoordinateCount cd.ℓ) (j : Fin (n + k)) :
    cd.zeta m y j = ∑ i, ((cd.κ j i : ℚ) : ℂ) * (cd.u0 m i + cd.tc y (Sum.inr (Sum.inl i))) +
      ∑ i, ((cd.κ' j i : ℚ) : ℂ) * y.2 i := by
  rw [zeta, zl_apply_eq_sum_add_sum, zetaConstantTerm]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

theorem zeta_emb
    (hdec : ∀ j, (Pi.single j (1 : ℚ) : Fin (n + k) → ℚ) =
      ∑ i, cd.κ j i • cd.μ i + ∑ i, cd.κ' j i • cd.μ' i)
    (m : ℕ) (x : X (n + k) 0) : cd.zeta m (cd.emb m x) = x.1 := by
  funext j
  rw [zeta_eq2]
  simp_rw [cd.u_emb m x]
  exact coordinate_decomposition_complex cd.μ cd.μ' cd.κ cd.κ' hdec x.1 j

theorem linearLink_embedding (hT : ∀ m, 1 ≤ cd.T m) (m : ℕ) (x : X (n + k) 0) :
    cd.hlin m (cd.emb m x) = cd.E0 m := by
  funext l
  have h1 := cd.E_emb hT m x l
  simp only [tc] at h1
  show cd.LinearFormValues x l - ((cd.T m : ℝ) : ℂ) * (cd.emb m x).1 (cd.sx (Sum.inr (Sum.inr l))) = cd.E0 m l
  linear_combination -h1

end FrameConstructionData

end

end ZilberPinkModular.MixedModularTorusCount.PilaWilkieClassClosure
