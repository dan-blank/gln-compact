import Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CurveStepStatement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CyclicMatrices
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.RationalPolarisation
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.MetabelianGroupStep
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.Q.R
open DworkFamily.F.Fr DworkFamily.R

section cls
variable {n p f : ℕ} {K : Type} [Field K] [Fact p.Prime] [CharP K p]

lemma exists_ne (hn : 0 < n) (M : GL (Fin n) K) : ∃ i j, M.val i j ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have e : M.val = 0 := Matrix.ext fun i j => h i j
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [e, Matrix.det_zero] at hd
  exact not_isUnit_zero hd

omit [Fact p.Prime] [CharP K p] in
lemma ratio (hn : 0 < n) {M : GL (Fin n) K} {μ ν : Kˣ} (h1 : C.Fix (p ^ f) ((μ : K) • M.val))
    (h2 : C.Fix (p ^ f) ((ν : K) • M.val)) : ((ν / μ : Kˣ) : K) ^ (p ^ f) = ((ν / μ : Kˣ) : K) := by
  obtain ⟨i, j, hij⟩ := exists_ne hn M
  have a := h1 i j
  have b := h2 i j
  simp only [Matrix.smul_apply, smul_eq_mul] at a b
  have hν : (ν : K) = ((ν / μ : Kˣ) : K) * μ := by
    rw [Units.val_div_eq_div_val, div_mul_cancel₀ _ μ.ne_zero]
  rw [hν, mul_assoc, mul_pow, a] at b
  exact mul_right_cancel₀ (mul_ne_zero μ.ne_zero hij) b

omit [Fact p.Prime] [CharP K p] in
lemma pow_q1 {r : K} (hr : r ≠ 0) (h : r ^ (p ^ f) = r) (hp : 0 < p) : r ^ (p ^ f - 1) = 1 := by
  have q1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ hp
  have : r ^ (p ^ f - 1) * r = 1 * r := by rw [← pow_succ, Nat.sub_add_cancel q1, h, one_mul]
  exact mul_right_cancel₀ hr this

variable (p f) in
def cv (M : GL (Fin n) K) : K :=
  if h : ∃ μ : Kˣ, C.Fix (p ^ f) ((μ : K) • M.val) then
    (((Classical.choose h : Kˣ) : K) • M.val).det ^ ((p ^ f - 1) / n) else 1

lemma det_smul_ne {M : GL (Fin n) K} (μ : Kˣ) : ((μ : K) • M.val).det ≠ 0 := by
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ μ.ne_zero) ((Matrix.isUnit_iff_isUnit_det _).1 M.isUnit).ne_zero

omit [CharP K p] in
theorem detClass_eq_det_pow (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {M : GL (Fin n) K} {μ : Kˣ}
    (h : C.Fix (p ^ f) ((μ : K) • M.val)) : cv p f M = ((μ : K) • M.val).det ^ ((p ^ f - 1) / n) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have ex : ∃ μ : Kˣ, C.Fix (p ^ f) ((μ : K) • M.val) := ⟨μ, h⟩
  unfold cv
  rw [dif_pos ex]
  set μ0 := Classical.choose ex
  have h0 : C.Fix (p ^ f) ((μ0 : K) • M.val) := Classical.choose_spec ex
  have hr := ratio hn h h0
  have e : (μ0 : K) • M.val = ((μ0 / μ : Kˣ) : K) • ((μ : K) • M.val) := by
    rw [smul_smul, Units.val_div_eq_div_val, div_mul_cancel₀ _ μ.ne_zero]
  rw [e, Matrix.det_smul, Fintype.card_fin, mul_pow, ← pow_mul, Nat.mul_div_cancel' hdv,
    pow_q1 (Units.ne_zero _) hr hp, one_mul]

omit [CharP K p] in
theorem detClass_mul (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {M N : GL (Fin n) K} {μ ν : Kˣ} [CharP K p]
    (h1 : C.Fix (p ^ f) ((μ : K) • M.val)) (h2 : C.Fix (p ^ f) ((ν : K) • N.val)) :
    cv p f (M * N) = cv p f M * cv p f N := by
  have e : ((μ * ν : Kˣ) : K) • (M * N).val = ((μ : K) • M.val) * ((ν : K) • N.val) := by
    rw [Units.val_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h3 : C.Fix (p ^ f) (((μ * ν : Kˣ) : K) • (M * N).val) := by rw [e]; exact fix_mul h1 h2
  rw [detClass_eq_det_pow hn hdv h1, detClass_eq_det_pow hn hdv h2, detClass_eq_det_pow hn hdv h3, e, Matrix.det_mul, mul_pow]

omit [CharP K p] in
theorem detClass_inv (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {M : GL (Fin n) K} {μ : Kˣ} [CharP K p]
    (h1 : C.Fix (p ^ f) ((μ : K) • M.val)) : cv p f M⁻¹ = (cv p f M)⁻¹ := by
  obtain ⟨M', hM'⟩ := D.gl_smul μ M
  have hi : (M'⁻¹).val = ((μ⁻¹ : Kˣ) : K) • M⁻¹.val := by
    apply D.inv_val_of
    rw [hM', Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  have h2 : C.Fix (p ^ f) (((μ⁻¹ : Kˣ) : K) • M⁻¹.val) := by
    rw [← hi]; exact fix_inv M' (by rw [hM']; exact h1)
  have one := detClass_mul hn hdv h1 h2
  rw [mul_inv_cancel] at one
  have c1 : cv p f (1 : GL (Fin n) K) = 1 := by
    rw [detClass_eq_det_pow hn hdv (μ := 1) (by simpa using (fix_one : C.Fix (p ^ f) (1 : Matrix (Fin n) (Fin n) K)))]
    simp
  rw [c1] at one
  have hne : cv p f M ≠ 0 := by
    rw [detClass_eq_det_pow hn hdv h1]; exact pow_ne_zero _ (det_smul_ne μ)
  exact (eq_inv_of_mul_eq_one_right one.symm)

omit [CharP K p] in
theorem detClass_eq_of_smul (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {M N : GL (Fin n) K} {μ : Kˣ} (c : Kˣ)
    (hN : N.val = (c : K) • M.val) (h1 : C.Fix (p ^ f) ((μ : K) • M.val)) : cv p f N = cv p f M := by
  have e : ((μ * c⁻¹ : Kˣ) : K) • N.val = (μ : K) • M.val := by
    rw [hN, smul_smul, Units.val_mul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have h2 : C.Fix (p ^ f) (((μ * c⁻¹ : Kˣ) : K) • N.val) := by rw [e]; exact h1
  rw [detClass_eq_det_pow hn hdv h1, detClass_eq_det_pow hn hdv h2, e]

omit [CharP K p] in
theorem cv_eq_one_of_pSq (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {M : GL (Fin n) K} (h : PSq (p ^ f) M) :
    cv p f M = 1 := by
  obtain ⟨μ, h1, x, hx, hxn⟩ := h
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact det_smul_ne (M := M) μ (by rw [← hxn, zero_pow hn.ne'])
  rw [detClass_eq_det_pow hn hdv h1, ← hxn, ← pow_mul, Nat.mul_div_cancel' hdv]
  exact pow_q1 hx0 hx (Fact.out : p.Prime).pos

omit [CharP K p] in
theorem pSq_of_cv_eq_one [IsAlgClosed K] (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {M : GL (Fin n) K} {μ : Kˣ}
    (h1 : C.Fix (p ^ f) ((μ : K) • M.val)) (h : cv p f M = 1) : PSq (p ^ f) M := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (((μ : K) • M.val).det) hn
  refine ⟨μ, h1, x, ?_, hx⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact det_smul_ne (M := M) μ (by rw [← hx, zero_pow hn.ne'])
  have q1 : 1 ≤ p ^ f := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  have e : x ^ (p ^ f - 1) = 1 := by
    rw [← Nat.mul_div_cancel' hdv, pow_mul, hx, ← detClass_eq_det_pow hn hdv h1, h]
  calc x ^ (p ^ f) = x ^ (p ^ f - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel q1]
    _ = x := by rw [e, one_mul]

end cls
end DworkFamily.Q.R
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.Q.R
open DworkFamily.F.Fr DworkFamily.R DworkFamily.R.B DworkFamily.C.ProjectiveNormaliserDeterminant PolarisedDeformation DworkFamily DworkFamily.F

section cls2
variable {n p f : ℕ} {K : Type} [Field K] [Fact p.Prime] [CharP K p]

lemma fix_inv_smul {M : GL (Fin n) K} {μ : Kˣ} (h1 : C.Fix (p ^ f) ((μ : K) • M.val)) :
    C.Fix (p ^ f) (((μ⁻¹ : Kˣ) : K) • M⁻¹.val) := by
  obtain ⟨M', hM'⟩ := D.gl_smul μ M
  have hi : (M'⁻¹).val = ((μ⁻¹ : Kˣ) : K) • M⁻¹.val := by
    apply D.inv_val_of
    rw [hM', Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  rw [← hi]; exact fix_inv M' (by rw [hM']; exact h1)

lemma fix_inv_smul_transposeInverse {M : GL (Fin n) K} {μ : Kˣ} (h1 : C.Fix (p ^ f) ((μ : K) • M.val)) :
    C.Fix (p ^ f) (((μ⁻¹ : Kˣ) : K) • (InverseTransposeHom₅ n K M).val) := by
  have h2 := fix_inv_smul h1
  intro i j
  rw [TH_val]
  simpa [Matrix.smul_apply, Matrix.transpose_apply] using h2 j i

theorem cv_TH_eq_inv (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {M : GL (Fin n) K} {μ : Kˣ}
    (h1 : C.Fix (p ^ f) ((μ : K) • M.val)) : cv p f (InverseTransposeHom₅ n K M) = (cv p f M)⁻¹ := by
  rw [← detClass_inv hn hdv h1, detClass_eq_det_pow hn hdv (fix_inv_smul_transposeInverse h1), detClass_eq_det_pow hn hdv (fix_inv_smul h1), TH_val,
    ← Matrix.transpose_smul, Matrix.det_transpose]

omit [CharP K p] in
theorem cv_eq_det_pow_of_fix (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {M : GL (Fin n) K} (h : C.Fix (p ^ f) M.val) :
    cv p f M = M.val.det ^ ((p ^ f - 1) / n) := by
  rw [detClass_eq_det_pow hn hdv (μ := 1) (by simpa using h)]
  simp

def dg (hn : 0 < n) (w : Kˣ) : GL (Fin n) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal fun i => if i = ⟨0, hn⟩ then (w : K) else 1) (by
    rw [Matrix.det_diagonal, Finset.prod_ite_eq']
    simp)

end cls2
end DworkFamily.Q.R
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.Q.R
open DworkFamily.F.Fr DworkFamily.R DworkFamily.R.B DworkFamily.C.ProjectiveNormaliserDeterminant PolarisedDeformation DworkFamily DworkFamily.F

section pr
variable {n : ℕ} {K : Type} [Field K] {L : Fld} {S : Sg (kp L)}

theorem polarisation_mul_eq_smul (A : PolarisedRepWithAdjoint S L n K) (hn : 0 < n) {h t : FunctionFieldGaloisGroup (kp L)} (hh : S.σ h ∉ Gal L) (ht : S.σ t ∈ Gal L) :
    ∃ c : Kˣ, (A.J (h * t)).val = (c : K) • (A.J h * InverseTransposeHom₅ n K (A.ρ t)).val := by
  have hht : S.σ (h * t) ∉ Gal L := fun e => hh (by
    have := (Gal L).mul_mem e ((Gal L).inv_mem ht)
    simpa [map_mul] using this)
  have e1 : ⇑(A.Ad (h * t)) = ⇑(A.Ad h) ∘ ⇑(A.Ad t) := by rw [map_mul, Equiv.Perm.coe_mul]
  rw [A.adjoint_eq_outer _ hht, A.adjoint_eq_outer _ hh, A.adi _ ht, C.InnerOuterScalars.out_comp_inn] at e1
  exact (C.scale₃ n K 1 1 (A.J (h * t)) (A.J h * InverseTransposeHom₅ n K (A.ρ t)) hn).2.1 e1

variable {p f : ℕ} [Fact p.Prime] [CharP K p]

lemma fix_mul_smul {M N : GL (Fin n) K} {μ ν : Kˣ} (h1 : C.Fix (p ^ f) ((μ : K) • M.val))
    (h2 : C.Fix (p ^ f) ((ν : K) • N.val)) : C.Fix (p ^ f) (((μ * ν : Kˣ) : K) • (M * N).val) := by
  have e : ((μ * ν : Kˣ) : K) • (M * N).val = ((μ : K) • M.val) * ((ν : K) • N.val) := by
    rw [Units.val_mul, Units.val_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [e]; exact fix_mul h1 h2

theorem cv_J_mul (hn : 0 < n) (hdv : n ∣ p ^ f - 1) (A : PolarisedRepWithAdjoint S L n K) {h t : FunctionFieldGaloisGroup (kp L)} (hh : S.σ h ∉ Gal L)
    (ht : S.σ t ∈ Gal L) {μ ν : Kˣ} (h1 : C.Fix (p ^ f) ((μ : K) • (A.J h).val))
    (h2 : C.Fix (p ^ f) ((ν : K) • (A.ρ t).val)) :
    cv p f (A.J (h * t)) = cv p f (A.J h) * (cv p f (A.ρ t))⁻¹ := by
  obtain ⟨c, hc⟩ := polarisation_mul_eq_smul A hn hh ht
  rw [detClass_eq_of_smul hn hdv c hc (fix_mul_smul h1 (fix_inv_smul_transposeInverse h2)), detClass_mul hn hdv h1 (fix_inv_smul_transposeInverse h2), cv_TH_eq_inv hn hdv h2]
end pr

end DworkFamily.Q.R
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial

noncomputable section
namespace DworkFamily.Q.R
open PolarisedDeformation DworkFamily DworkFamily.F DworkFamily.R DworkFamily.F.Fr

section gr
variable {L : Fld} {S : Sg (kp L)} {n : ℕ}

structure GoursatRationalStructure {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (q : ℕ) (Ap : PolarisedRepWithAdjoint S L n (kl p)) (Al : PolarisedRepWithAdjoint S L n (kl l)) : Prop where
  rat : ∀ h, S.σ h ∈ Gal L → IsProjRational q (Ap.ρ h)
  projFixedOutside : ∀ h, S.σ h ∉ Gal L → IsProjRational q (Ap.J h)
  sur : ∀ M : GL (Fin n) (kl p), PSq q M → ∃ k, S.σ k = 1 ∧ ⇑(Ap.Ad k) = C.inn M.val
  goursat_joint_surjective : ∀ k₁ k₂, S.σ k₁ = 1 → S.σ k₂ = 1 → ∃ k, S.σ k = 1 ∧ Ap.Ad k = Ap.Ad k₁ ∧ Al.Ad k = Al.Ad k₂

def ConjugateByGeometricDetClass {p : ℕ} [Fact p.Prime] (f : ℕ) (A B : PolarisedRepWithAdjoint S L n (kl p)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (Hs : Set G) : Prop :=
  ∃ Z : GL (Fin n) (kl p), C.Fix (p ^ f) Z.val ∧ (∃ k, S.σ k = 1 ∧ cv p f Z = cv p f (A.ρ k)) ∧
    ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ Hs → ⇑(A.Ad g) ∘ C.inn Z.val = C.inn Z.val ∘ ⇑(B.Ad g)
end gr

section cvk
variable {L : Fld} {S : Sg (kp L)} {n p f : ℕ} {K : Type} [Field K] [Fact p.Prime] [CharP K p]

theorem rho_one (A : PolarisedRepWithAdjoint S L n K) : A.ρ 1 = 1 := by
  have one : S.σ 1 ∈ Gal L := by rw [map_one]; exact (Gal L).one_mem
  have h := A.mul 1 1 one one
  rw [mul_one] at h
  exact (mul_eq_left.1 h.symm)

theorem detClass_one (hn : 0 < n) (hdv : n ∣ p ^ f - 1) : cv p f (1 : GL (Fin n) K) = 1 := by
  rw [cv_eq_det_pow_of_fix hn hdv (by simpa using (fix_one : C.Fix (p ^ f) (1 : Matrix (Fin n) (Fin n) K)))]
  simp

theorem rho_inv (A : PolarisedRepWithAdjoint S L n K) {k : FunctionFieldGaloisGroup (kp L)} (hk : S.σ k ∈ Gal L) : A.ρ k⁻¹ = (A.ρ k)⁻¹ := by
  have hk' : S.σ k⁻¹ ∈ Gal L := by rw [map_inv]; exact (Gal L).inv_mem hk
  have h := A.mul k⁻¹ k hk' hk
  rw [inv_mul_cancel, rho_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

end cvk

section key
variable {L : Fld} {S : Sg (kp L)} {n p f : ℕ} [Fact p.Prime]

theorem exists_geometric_adjoint_eq_inner {l : ℕ} [Fact l.Prime] (hn : 0 < n) (hdv : n ∣ p ^ f - 1) {Ap : PolarisedRepWithAdjoint S L n (kl p)}
    {Al : PolarisedRepWithAdjoint S L n (kl l)} (hG : GoursatRationalStructure (p ^ f) Ap Al) (M : GL (Fin n) (kl p)) {μ : (kl p)ˣ}
    (hM : C.Fix (p ^ f) ((μ : kl p) • M.val)) (k : FunctionFieldGaloisGroup (kp L)) (hk : S.σ k = 1)
    (hc : cv p f M = cv p f (Ap.ρ k)) : ∃ k', S.σ k' = 1 ∧ ⇑(Ap.Ad k') = C.inn M.val := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl p) := ValuationSubring.isAlgClosed_residueField _
  have hkL : S.σ k ∈ Gal L := by rw [hk]; exact (Gal L).one_mem
  obtain ⟨ν, hν⟩ := hG.rat k hkL
  have h2 := fix_mul_smul hM (fix_inv_smul hν)
  have hc1 : cv p f (M * (Ap.ρ k)⁻¹) = 1 := by
    rw [detClass_mul hn hdv hM (fix_inv_smul hν), detClass_inv hn hdv hν, hc, mul_inv_cancel₀]
    rw [detClass_eq_det_pow hn hdv hν]; exact pow_ne_zero _ (det_smul_ne ν)
  obtain ⟨k₁, hk₁, e₁⟩ := hG.sur _ (pSq_of_cv_eq_one hn hdv h2 hc1)
  refine ⟨k₁ * k, by rw [map_mul, hk₁, hk, one_mul], ?_⟩
  rw [map_mul, Equiv.Perm.coe_mul, e₁, Ap.adi k hkL, H.inn_comp_inn, inv_mul_cancel_right]

theorem exists_simultaneous_adjoint_conj {l : ℕ} [Fact l.Prime] (hn : 0 < n) (hdv : n ∣ p ^ f - 1) (Ap Bp : PolarisedRepWithAdjoint S L n (kl p))
    (Al Bl : PolarisedRepWithAdjoint S L n (kl l)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (hG : GoursatRationalStructure (p ^ f) Ap Al)
    (hr : ∀ h, S.σ h ∈ Gal L → IsProjRational (p ^ f) (Bp.ρ h))
    (hj : ∀ h, S.σ h ∉ Gal L → IsProjRational (p ^ f) (Bp.J h)) (hB : ∀ h h', MemPlaceDecompositionGroup p0 h' → S.σ h' = S.σ h → Bl.Ad h = Al.Ad h')
    (cρ : ∀ h, S.σ h ∈ Gal L → ∃ k, S.σ k = 1 ∧ cv p f (Ap.ρ h) = cv p f (Ap.ρ k) * cv p f (Bp.ρ h))
    (cJ : ∀ h, S.σ h ∉ Gal L → ∃ k, S.σ k = 1 ∧ cv p f (Ap.J h) = cv p f (Ap.ρ k) * cv p f (Bp.J h)) :
    (∀ h, ∃ k, S.σ k = 1 ∧ Ap.Ad h = Ap.Ad k * Bp.Ad h ∧ Al.Ad h = Al.Ad k * Bl.Ad h) ∧
    ∀ Hs, ConjugateByGeometricDetClass f Ap Bp p0 Hs → ∃ k, S.σ k = 1 ∧ Al.Ad k = 1 ∧ ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ Hs →
      Ap.Ad g * Ap.Ad k = Ap.Ad k * Bp.Ad g ∧ Al.Ad g * Al.Ad k = Al.Ad k * Bl.Ad g := by
  have : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have ne : ∀ (M : GL (Fin n) (kl p)) (μ : (kl p)ˣ), C.Fix (p ^ f) ((μ : kl p) • M.val) → cv p f M ≠ 0 :=
    fun M μ h => by rw [detClass_eq_det_pow hn hdv h]; exact pow_ne_zero _ (det_smul_ne μ)
  have step : ∀ h, ∃ k, S.σ k = 1 ∧ Ap.Ad h = Ap.Ad k * Bp.Ad h := by
    intro h
    by_cases hi : S.σ h ∈ Gal L
    · obtain ⟨μ, hμ⟩ := hG.rat h hi
      obtain ⟨ν, hν⟩ := hr h hi
      obtain ⟨k₀, hk₀, hc⟩ := cρ h hi
      obtain ⟨k, hk, hA⟩ := exists_geometric_adjoint_eq_inner hn hdv hG (Ap.ρ h * (Bp.ρ h)⁻¹) (fix_mul_smul hμ (fix_inv_smul hν)) k₀ hk₀
        (by rw [detClass_mul hn hdv hμ (fix_inv_smul hν), detClass_inv hn hdv hν, hc, mul_inv_cancel_right₀ (ne _ _ hν)])
      refine ⟨k, hk, Equiv.ext fun x => ?_⟩
      have e := C.InnerOuterScalars.innerConj_mul_eq_comp (Ap.ρ h * (Bp.ρ h)⁻¹) (Bp.ρ h)
      rw [inv_mul_cancel_right] at e
      have e2 := congrFun e x
      rw [Equiv.Perm.mul_apply, Ap.adi h hi |> fun t => congrFun t x, hA, Bp.adi h hi]
      exact e2
    · obtain ⟨μ, hμ⟩ := hG.projFixedOutside h hi
      obtain ⟨ν, hν⟩ := hj h hi
      obtain ⟨k₀, hk₀, hc⟩ := cJ h hi
      obtain ⟨k, hk, hA⟩ := exists_geometric_adjoint_eq_inner hn hdv hG (Ap.J h * (Bp.J h)⁻¹) (fix_mul_smul hμ (fix_inv_smul hν)) k₀ hk₀
        (by rw [detClass_mul hn hdv hμ (fix_inv_smul hν), detClass_inv hn hdv hν, hc, mul_inv_cancel_right₀ (ne _ _ hν)])
      refine ⟨k, hk, Equiv.ext fun x => ?_⟩
      have e := C.InnerOuterScalars.innerAut_comp_outerAut (Ap.J h * (Bp.J h)⁻¹) (Bp.J h)
      rw [inv_mul_cancel_right] at e
      have e2 := congrFun e x
      rw [Equiv.Perm.mul_apply, Ap.adjoint_eq_outer h hi |> fun t => congrFun t x, hA, Bp.adjoint_eq_outer h hi]
      exact e2.symm
  refine ⟨fun h => ?_, fun Hs hz => ?_⟩
  · obtain ⟨k₁, hk₁, e₁⟩ := step h
    obtain ⟨h', hst, hσ⟩ := S.lift 0 p0 (S.σ h) (S.mem h) (map_zero _)
    have hk₂ : S.σ (h * h'⁻¹) = 1 := by rw [map_mul, map_inv, hσ, mul_inv_cancel]
    obtain ⟨k, hk, ha, hl⟩ := hG.goursat_joint_surjective k₁ (h * h'⁻¹) hk₁ hk₂
    refine ⟨k, hk, by rw [ha]; exact e₁, ?_⟩
    rw [hl, hB h h' hst hσ, map_mul, map_inv, inv_mul_cancel_right]
  · obtain ⟨Z, hZf, ⟨k₀, hk₀, hcZ⟩, hZ⟩ := hz
    obtain ⟨k₁, hk₁, e₁⟩ := exists_geometric_adjoint_eq_inner hn hdv hG Z (μ := 1) (by simpa using hZf) k₀ hk₀ hcZ
    obtain ⟨k, hk, ha, hl⟩ := hG.goursat_joint_surjective k₁ 1 hk₁ (map_one _)
    have hl1 : Al.Ad k = 1 := by rw [hl, map_one]
    refine ⟨k, hk, hl1, fun g hs hm => ⟨Equiv.ext fun x => ?_, ?_⟩⟩
    · have e := congrFun (hZ g hs hm) x
      simp only [Function.comp_apply] at e
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ha, congrFun e₁]
      rw [congrFun e₁]
      exact e
    · rw [hl1, mul_one, one_mul]
      exact (hB g g hs rfl).symm
end key
end DworkFamily.Q.R
end
end
