import Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.BasePoint
import Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.PeriodSupport
import Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.KernelsAndMinors
import Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.CompoundMatrices
import Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.SemistableImpliesDeRham
import Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.PeriodMatrixInvariants
import Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.TorsionFreeQuotient
import Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.ContinuousFamilies
import Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.InvariantIdempotents
import Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.FrobeniusOnPeriodRings
import Reciprocity.RegularWeight.PadicHodgeTheory.SemistableBase.WeilDeligneFrobenius
import Reciprocity.RegularWeight.PadicHodgeTheory.WeightChangeAtP.BlockDiagonalBasis
section

open scoped TensorProduct Matrix
open PadicHodge BreuilKisin

namespace PeriodModule
namespace WedgeColumnOrder
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section dat
variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {m : ℕ} {lam : Sg E → Fin m → ℕ}
  {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {F : ℕ} [NeZero F]
  {ε : ZMod F → AinfWithCoefficients p (OE E)} {α : ZMod F → Fin m → OE E} {ν : ZMod F → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

theorem del_map (σ : Sg E) :
    (Del lam (inc (le_refl E))).map (G.piD σ) = Matrix.diagonal fun l => G.xiBdRPlus p ^ lam σ l := by
  unfold Del
  rw [Matrix.diagonal_map (map_zero _)]
  congr 1; funext l
  rw [map_sum]
  have e : ∀ τ : Sg E, xD (inc (le_refl E)) (eS E τ) = eS E τ := fun τ =>
    Mor.D_id (mx (inc (le_refl E))) (fun _ => rfl) (fun _ => rfl) _ _
  simp only [e, map_mul, map_pow, G.deRhamProj_embeddingIdempotent, G.deRhamProj_xi, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single σ (fun b _ hb => if_neg (Ne.symm hb)) (fun h => absurd (Finset.mem_univ σ) h), if_pos rfl]

theorem p_map (σ : Sg E) : (δ.P.map (iota p (OE E))).map (G.piD σ) = δ.P.map (BreuilKisin.GaloisInvariantsOfPeriods.pI σ) := by
  ext a b; simp [BreuilKisin.GaloisInvariantsOfPeriods.pI, ← PadicHodge.coe_bmaxToDeRham_eq_iota (integers_isCoefficientRing E)]

end dat

end
end WedgeColumnOrder
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace TriangularCompoundMatrix
noncomputable section

def idx {N i : ℕ} (s : Sub N i) : ℕ := ∑ a ∈ s.1, a.val

theorem sum_emb {N i : ℕ} (s : Sub N i) (F : Fin N → ℕ) : ∑ r, F (s.1.orderEmbOfFin s.2 r) = ∑ l ∈ s.1, F l := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s.1 s.2]
  rw [Finset.sum_map]
  rfl

theorem image_emb {N i : ℕ} (s : Sub N i) : Finset.univ.image (fun r => s.1.orderEmbOfFin s.2 r) = s.1 := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s.1 s.2]
  rw [Finset.map_eq_image]
  rfl

variable {R : Type} [CommRing R]

theorem cmp_up {N i : ℕ} (M : Matrix (Fin N) (Fin N) R) (hM : ∀ a b, b < a → M a b = 0) (s u : Sub N i)
    (h : cmp i M s u ≠ 0) : idx s ≤ idx u ∧ (idx s = idx u → s = u) := by
  unfold cmp at h
  rw [Matrix.det_apply] at h
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hprod : ∏ r, (M.submatrix (fun a => s.1.orderEmbOfFin s.2 a) (fun a => u.1.orderEmbOfFin u.2 a)) (σ r) r ≠ 0 := by
    intro h0; apply hσ; rw [h0, smul_zero]
  have hle : ∀ r, (s.1.orderEmbOfFin s.2 (σ r)) ≤ u.1.orderEmbOfFin u.2 r := by
    intro r
    by_contra hc
    push Not at hc
    exact hprod (Finset.prod_eq_zero (Finset.mem_univ r) (by simp only [Matrix.submatrix_apply]; exact hM _ _ hc))
  have hsum : ∑ r, (s.1.orderEmbOfFin s.2 (σ r)).val = idx s := by
    rw [idx, ← sum_emb s (fun a => a.val)]
    exact Equiv.sum_comp σ (fun r => (s.1.orderEmbOfFin s.2 r).val)
  have hsu : ∑ r, (s.1.orderEmbOfFin s.2 (σ r)).val ≤ ∑ r, (u.1.orderEmbOfFin u.2 r).val :=
    Finset.sum_le_sum fun r _ => hle r
  rw [hsum, sum_emb u (fun a => a.val)] at hsu
  refine ⟨hsu, fun he => ?_⟩
  have heq : ∀ r, (s.1.orderEmbOfFin s.2 (σ r)) = u.1.orderEmbOfFin u.2 r := by
    have h2 : ∑ r, (s.1.orderEmbOfFin s.2 (σ r)).val = ∑ r, (u.1.orderEmbOfFin u.2 r).val := by
      rw [hsum, sum_emb u (fun a => a.val)]; exact he
    intro r
    have := (Finset.sum_eq_sum_iff_of_le fun r _ => (Fin.le_def.1 (hle r))).1 h2 r (Finset.mem_univ r)
    exact Fin.ext this
  apply Subtype.ext
  rw [← image_emb s, ← image_emb u]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨σ.symm r, by rw [← heq, Equiv.apply_symm_apply]⟩
  · rintro ⟨r, rfl⟩; exact ⟨σ r, heq r⟩

theorem cmp_up_diag {N i : ℕ} (M : Matrix (Fin N) (Fin N) R) (hM : ∀ a b, b < a → M a b = 0) (s : Sub N i) :
    cmp i M s s = ∏ a ∈ s.1, M a a := by
  unfold cmp
  rw [Matrix.det_of_isUpperTriangular, ← SemistableCompatibility.TuplePeriodBlocks.prod_emb s (fun x => M x x)]
  · rfl
  · intro a b hab
    exact hM _ _ ((s.1.orderEmbOfFin s.2).strictMono hab)

end
end TriangularCompoundMatrix
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace VectorEquivarianceCancel
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cancel_vec {B : Type} [CommRing B] (Pw Qw : Matrix ι ι B) (u : B) (hu : u ∈ nonZeroDivisors B)
    (hQP : Qw * Pw = u • (1 : Matrix ι ι B)) (w : ι → B) (h : Pw *ᵥ w = 0) : w = 0 := by
  have e : Qw *ᵥ (Pw *ᵥ w) = u • w := by rw [Matrix.mulVec_mulVec, hQP, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_zero] at e
  funext s
  have := congrFun e s
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
  exact (mem_nonZeroDivisors_iff.1 hu).2 _ (by rw [mul_comm]; exact this.symm)

omit [DecidableEq ι] in
theorem map_mv {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix ι ι R) (v : ι → R) :
    M.map f *ᵥ (fun s => f (v s)) = fun s => f ((M *ᵥ v) s) :=
  funext fun s => (RingHom.map_mulVec f M v s).symm

theorem pz {B : Type} [CommRing B] (Pw Qw : Matrix ι ι B) (u : B) (hPQ : Pw * Qw = u • (1 : Matrix ι ι B))
    (x : ι → B) : Pw *ᵥ (Qw *ᵥ x) = u • x := by
  rw [Matrix.mulVec_mulVec, hPQ, Matrix.smul_mulVec, Matrix.one_mulVec]

theorem frob_z (Pw Qw : Matrix ι ι (BmaxPlusWithCoefficients p (OE E))) (u : BmaxPlusWithCoefficients p (OE E)) (hu : u ∈ nonZeroDivisors (BmaxPlusWithCoefficients p (OE E)))
    (hQP : Qw * Pw = u • (1 : Matrix ι ι _)) (hPQ : Pw * Qw = u • (1 : Matrix ι ι _)) (d : ι → BmaxPlusWithCoefficients p (OE E))
    (hφ : Pw.map (BreuilKisin.fB (p := p) (OE E)) = Pw * Matrix.diagonal d) (c' : ℕ)
    (hut : BreuilKisin.fB (p := p) (OE E) u = (p : BmaxPlusWithCoefficients p (OE E)) ^ c' * u) (g : ℕ) (x : ι → BmaxPlusWithCoefficients p (OE E))
    (hx : ∀ s, BreuilKisin.fB (p := p) (OE E) (x s) = (p : BmaxPlusWithCoefficients p (OE E)) ^ g * x s) (s : ι) :
    d s * BreuilKisin.fB (p := p) (OE E) ((Qw *ᵥ x) s) = (p : BmaxPlusWithCoefficients p (OE E)) ^ (g + c') * (Qw *ᵥ x) s := by
  set z := Qw *ᵥ x with hz
  have e1 : Pw *ᵥ (fun s => d s * BreuilKisin.fB (p := p) (OE E) (z s)) = fun s => (p : BmaxPlusWithCoefficients p (OE E)) ^ (g + c') * u * x s := by
    have : (fun s => d s * BreuilKisin.fB (p := p) (OE E) (z s)) = Matrix.diagonal d *ᵥ (fun s => BreuilKisin.fB (p := p) (OE E) (z s)) := by
      funext s; rw [Matrix.mulVec_diagonal]
    rw [this, Matrix.mulVec_mulVec, ← hφ, map_mv, hz, pz Pw Qw u hPQ]
    funext s
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, hx, hut]
    ring
  have e2 : Pw *ᵥ (fun s => (p : BmaxPlusWithCoefficients p (OE E)) ^ (g + c') * z s) = fun s => (p : BmaxPlusWithCoefficients p (OE E)) ^ (g + c') * u * x s := by
    have : (fun s => (p : BmaxPlusWithCoefficients p (OE E)) ^ (g + c') * z s) = ((p : BmaxPlusWithCoefficients p (OE E)) ^ (g + c')) • z := rfl
    rw [this, Matrix.mulVec_smul, hz, pz Pw Qw u hPQ]
    funext s; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have e3 := cancel_vec Pw Qw u hu hQP (fun s => d s * BreuilKisin.fB (p := p) (OE E) (z s) - (p : BmaxPlusWithCoefficients p (OE E)) ^ (g + c') * z s)
    (by
      have : (fun s => d s * BreuilKisin.fB (p := p) (OE E) (z s) - (p : BmaxPlusWithCoefficients p (OE E)) ^ (g + c') * z s) =
          (fun s => d s * BreuilKisin.fB (p := p) (OE E) (z s)) - fun s => (p : BmaxPlusWithCoefficients p (OE E)) ^ (g + c') * z s := rfl
      rw [this, Matrix.mulVec_sub, e1, e2, sub_self])
  exact sub_eq_zero.1 (congrFun e3 s)

theorem gal_z (Pw Qw : Matrix ι ι (BmaxPlusWithCoefficients p (OE E))) (u : BmaxPlusWithCoefficients p (OE E)) (hu : u ∈ nonZeroDivisors (BmaxPlusWithCoefficients p (OE E)))
    (hQP : Qw * Pw = u • (1 : Matrix ι ι _)) (hPQ : Pw * Qw = u • (1 : Matrix ι ι _)) (h : Γ p)
    (V : Matrix ι ι (OE E)) (Mh : Matrix ι ι (BmaxPlusWithCoefficients p (OE E)))
    (hrel : V.map (BreuilKisin.aB (p := p) (OE E)) * Pw.map (BreuilKisin.gB (p := p) (OE E) h) = Pw * Mh) (c' : ℕ)
    (hut : BreuilKisin.gB (p := p) (OE E) h u = PadicHodge.W.zB p (OE E) (chi h) ^ c' * u) (g : ℕ) (x : ι → BmaxPlusWithCoefficients p (OE E))
    (hx : V.map (BreuilKisin.aB (p := p) (OE E)) *ᵥ (fun s => BreuilKisin.gB (p := p) (OE E) h (x s)) = PadicHodge.W.zB p (OE E) (chi h) ^ g • x) :
    Mh *ᵥ (fun s => BreuilKisin.gB (p := p) (OE E) h ((Qw *ᵥ x) s)) = PadicHodge.W.zB p (OE E) (chi h) ^ (g + c') • (Qw *ᵥ x) := by
  set z := Qw *ᵥ x with hz
  refine cancel_vec Pw Qw u hu hQP _ ?_ |> fun e => sub_eq_zero.1 e
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← hrel, ← Matrix.mulVec_mulVec, map_mv, hz,
    pz Pw Qw u hPQ, Matrix.mulVec_smul, pz Pw Qw u hPQ]
  have : (fun s => BreuilKisin.gB (p := p) (OE E) h ((u • x) s)) = BreuilKisin.gB (p := p) (OE E) h u • fun s => BreuilKisin.gB (p := p) (OE E) h (x s) := by
    funext s; simp [map_mul]
  rw [this, Matrix.mulVec_smul, hx, hut, smul_smul, smul_smul, sub_eq_zero]
  congr 1
  ring

end
end VectorEquivarianceCancel
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace TriangularInduction
noncomputable section

theorem tri_ind {ι G B : Type} [Fintype ι] [DecidableEq ι] [CommRing B] (H : Set G) (σ : G → B →+* B)
    (Mh Uh : G → Matrix ι ι B) (Dh : G → ι → B) (c : G → B) (w : ι → ℕ) (s₀ : ι) (z : ι → B)
    (hmin : ∀ s, w s₀ ≤ w s) (hM : ∀ h ∈ H, ∀ s v, Mh h s v = Dh h s * Uh h s v) (hU1 : ∀ h ∈ H, ∀ s, Uh h s s = 1)
    (hUup : ∀ h ∈ H, ∀ s v, Uh h s v ≠ 0 → v ≠ s → w s < w v)
    (hz : ∀ h ∈ H, Mh h *ᵥ (fun s => σ h (z s)) = c h • z)
    (hvan : ∀ s, s ≠ s₀ → (∀ h ∈ H, Dh h s * σ h (z s) = c h * z s) → z s = 0) :
    (∀ s, s ≠ s₀ → z s = 0) ∧ ∀ h ∈ H, Dh h s₀ * σ h (z s₀) = c h * z s₀ := by
  have hrow : ∀ s, (∀ v, v ≠ s → w s < w v → z v = 0) → ∀ h ∈ H, Dh h s * σ h (z s) = c h * z s := by
    intro s hv h hh
    have e := congrFun (hz h hh) s
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at e
    rw [← e, Finset.sum_eq_single s]
    · rw [hM h hh, hU1 h hh, mul_one]
    · intro v _ hvs
      rw [hM h hh]
      by_cases hU : Uh h s v = 0
      · rw [hU, mul_zero, zero_mul]
      · rw [hv v hvs (hUup h hh s v hU hvs), map_zero, mul_zero]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  set K := (Finset.univ.sup w) + 1 with hK
  have hwK : ∀ s, w s < K := fun s => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ s))
  have key : ∀ d, ∀ s, K ≤ w s + d → s ≠ s₀ → z s = 0 := by
    intro d
    induction d with
    | zero => intro s hs; have := hwK s; omega
    | succ d ih =>
      intro s hs hs0
      refine hvan s hs0 (hrow s fun v hvs hlt => ?_)
      by_cases hv0 : v = s₀
      · have := hmin s; rw [hv0] at hlt; omega
      · exact ih v (by omega) hv0
  have hall : ∀ s, s ≠ s₀ → z s = 0 := fun s hs => key K s (by omega) hs
  exact ⟨hall, hrow s₀ fun v hv _ => hall v hv⟩

end
end TriangularInduction
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
open BlockCopiesTriangular
namespace TupleWedgeEquivariance
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n₀ m : ℕ} {o : Fin (n₀ * m) ≃ Fin n₀ × Fin m}
  {lam : Sg E → Fin m → ℕ} {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {f : ℕ} [NeZero f]
  {ε : ZMod f → AinfWithCoefficients p (OE E)} {α : ZMod f → Fin m → OE E} {ν : ZMod f → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

theorem map_smul' {ι R S : Type} [CommRing R] [CommRing S] (F : R →+* S) (c : R) (M : Matrix ι ι R) :
    (c • M).map F = F c • M.map F := by
  ext a b; simp

theorem frobenius_blockTuple_period (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs) :
    (bT o δ.P).map (BreuilKisin.fB (p := p) (OE E)) = bT o δ.P * Matrix.diagonal (fun l => UnipotentCompoundMatrix.dA ε α (o l).2) := by
  rw [bT_map_eq_bT_map _ _ (map_zero _), show δ.P.map (BreuilKisin.fB (p := p) (OE E)) = δ.P * δ.A0.val from δ.phi,
    ← bT_mul_bT, UnipotentCompoundMatrix.a0_diag hG, bT_diagonal]

theorem galois_blockTuple_period {H : Subgroup (Γ p)} {ρ₀ : Γ p → GL (Fin m) (OE E)} (hN : SemistableCompatibility.GalN δ N H ρ₀)
    (χ' : Fin n₀ → Γ p → (OE E)ˣ) (ρ : Γ p → GL (Fin (n₀ * m)) (OE E))
    (hρ : ∀ h ∈ H, (ρ h).val = Matrix.diagonal (fun l => (χ' (o l).1 h : OE E)) * bT o (ρ₀ h).val)
    (h : Γ p) (hh : h ∈ H) :
    (ρ h).val.map (BreuilKisin.aB (p := p) (OE E)) * (bT o δ.P).map (BreuilKisin.gB (p := p) (OE E) h) =
      bT o δ.P * (Matrix.diagonal (fun l => BreuilKisin.aB (p := p) (OE E) (χ' (o l).1 h)) * bT o (SemistableCompatibility.rexp N h)) := by
  rw [hρ h hh, Matrix.map_mul, Matrix.diagonal_map (map_zero _), bT_map_eq_bT_map _ _ (map_zero _), bT_map_eq_bT_map _ _ (map_zero _),
    Matrix.mul_assoc, bT_mul_bT, show (ρ₀ h).val.map (BreuilKisin.aB (p := p) (OE E)) * δ.P.map (BreuilKisin.gB (p := p) (OE E) h) =
      δ.P * SemistableCompatibility.rexp N h from hN.inv h hh, ← bT_mul_bT, ← Matrix.mul_assoc,
    diag_comm (fun a => BreuilKisin.aB (p := p) (OE E) (χ' a h)), Matrix.mul_assoc]

theorem pqT : bT o δ.P * bT o δ.Q = tB p (OE E) ^ δ.c • (1 : Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) _) := by
  rw [bT_mul_bT, δ.PQ, bT_smul_eq_smul, bT_one_eq_one]

theorem t_mem_nonZeroDivisors₂ : tB p (OE E) ∈ nonZeroDivisors (BmaxPlusWithCoefficients p (OE E)) := (PadicHodge.max _ (PadicHodge.integers_isCoefficientRing E)).t_nzd

theorem qpT : bT o δ.Q * bT o δ.P = tB p (OE E) ^ δ.c • (1 : Matrix (Fin (n₀ * m)) (Fin (n₀ * m)) _) :=
  FrobeniusEigenvalueNonzero.mul_comm_eq_smul_one_of_nonZeroDivisor _ _ _ (pow_mem t_mem_nonZeroDivisors₂ _) pqT

theorem compound_P_mul_compound_Q (i : ℕ) : cmp i (bT o δ.P) * cmp i (bT o δ.Q) = (tB p (OE E) ^ δ.c) ^ i • (1 : Matrix (Sub (n₀ * m) i) _ _) := by
  rw [← compound_laws.mul, pqT, compound_laws.smul, compound_laws.one]

theorem compound_Q_mul_compound_P (i : ℕ) : cmp i (bT o δ.Q) * cmp i (bT o δ.P) = (tB p (OE E) ^ δ.c) ^ i • (1 : Matrix (Sub (n₀ * m) i) _ _) := by
  rw [← compound_laws.mul, qpT, compound_laws.smul, compound_laws.one]

theorem compound_map_frobenius (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs) (i : ℕ) :
    (cmp i (bT o δ.P)).map (BreuilKisin.fB (p := p) (OE E)) =
      cmp i (bT o δ.P) * Matrix.diagonal (fun s : Sub (n₀ * m) i => ∏ l ∈ s.1, UnipotentCompoundMatrix.dA ε α (o l).2) := by
  rw [← compound_laws.map, frobenius_blockTuple_period hG, compound_laws.mul, compound_laws.diag]

theorem wedge_galois_equivariant {H : Subgroup (Γ p)} {ρ₀ : Γ p → GL (Fin m) (OE E)} (hN : SemistableCompatibility.GalN δ N H ρ₀)
    (χ' : Fin n₀ → Γ p → (OE E)ˣ) (ρ : Γ p → GL (Fin (n₀ * m)) (OE E))
    (hρ : ∀ h ∈ H, (ρ h).val = Matrix.diagonal (fun l => (χ' (o l).1 h : OE E)) * bT o (ρ₀ h).val)
    (i : ℕ) (η : Γ p → (OE E)ˣ) (h : Γ p) (hh : h ∈ H) :
    (twistedExteriorPower₂ i (fun h => (ρ h).val) η h).map (BreuilKisin.aB (p := p) (OE E)) * (cmp i (bT o δ.P)).map (BreuilKisin.gB (p := p) (OE E) h) =
      cmp i (bT o δ.P) * (BreuilKisin.aB (p := p) (OE E) ((η h)⁻¹ : (OE E)ˣ) •
        (Matrix.diagonal (fun s : Sub (n₀ * m) i => ∏ l ∈ s.1, BreuilKisin.aB (p := p) (OE E) (χ' (o l).1 h)) *
          cmp i (bT o (SemistableCompatibility.rexp N h)))) := by
  unfold twistedExteriorPower₂
  rw [map_smul', ← compound_laws.map, ← compound_laws.map, Matrix.smul_mul, ← compound_laws.mul, galois_blockTuple_period hN χ' ρ hρ h hh, compound_laws.mul, compound_laws.mul,
    compound_laws.diag, Matrix.mul_smul]

end
end TupleWedgeEquivariance
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
open BlockCopiesTriangular TupleWedgeEquivariance
namespace TupleExponentialTriangular
noncomputable section
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n₀ m : ℕ} {o : Fin (n₀ * m) ≃ Fin n₀ × Fin m}
  {lam : Sg E → Fin m → ℕ} {δ : Dat lam (inc (le_refl E))} {N : Matrix (Fin m) (Fin m) (BmaxPlusWithCoefficients p (OE E))} {f : ℕ} [NeZero f]
  {ε : ZMod f → AinfWithCoefficients p (OE E)} {α : ZMod f → Fin m → OE E} {ν : ZMod f → Matrix (Fin m) (Fin m) (OE E)}
  {cs : Sg E → ∀ i : ℕ, i ≤ m → SemistableCompatibility.FinSubsetsOfCard m i}

theorem rexp_up (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs) (h : Γ p) (a b : Fin m) (hab : b < a) : SemistableCompatibility.rexp N h a b = 0 :=
  UnipotentCompoundMatrix.blockTriangular_nexp (UnipotentCompoundMatrix.strictUpper_smul_monodromy hG _) hab

theorem rexp_diag {H : Subgroup (Γ p)} {ρ₀ : Γ p → GL (Fin m) (OE E)} (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs)
    (hN : SemistableCompatibility.GalN δ N H ρ₀) (h : Γ p) (a : Fin m) : SemistableCompatibility.rexp N h a a = 1 :=
  UnipotentCompoundMatrix.nexp_apply_self_eq_one (UnipotentCompoundMatrix.strictUpper_smul_monodromy hG _) (hN.mon.nil.smul _) a

theorem idx_lt_of_compound_exp_ne_zero (hO : SemistableCompatibility.OrdMono o) (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs) (h : Γ p) (i : ℕ) (s v : Sub (n₀ * m) i)
    (hne : cmp i (bT o (SemistableCompatibility.rexp N h)) s v ≠ 0) (hvs : v ≠ s) : TriangularCompoundMatrix.idx s < TriangularCompoundMatrix.idx v := by
  obtain ⟨h1, h2⟩ := TriangularCompoundMatrix.cmp_up _ (fun a b hab => bT_apply_eq_zero_of_upperTriangular hO _ (rexp_up hG h) a b hab) s v hne
  rcases h1.lt_or_eq with h3 | h3
  · exact h3
  · exact absurd (h2 h3).symm hvs

theorem compound_exp_diag_eq_one {H : Subgroup (Γ p)} {ρ₀ : Γ p → GL (Fin m) (OE E)} (hO : SemistableCompatibility.OrdMono o)
    (hG : SemistableCompatibility.GenericSemistableDatum lam δ N f ε α ν cs) (hN : SemistableCompatibility.GalN δ N H ρ₀) (h : Γ p) (i : ℕ) (s : Sub (n₀ * m) i) :
    cmp i (bT o (SemistableCompatibility.rexp N h)) s s = 1 := by
  rw [TriangularCompoundMatrix.cmp_up_diag _ (fun a b hab => bT_apply_eq_zero_of_upperTriangular hO _ (rexp_up hG h) a b hab)]
  exact Finset.prod_eq_one fun l _ => by rw [bT_apply_self, rexp_diag hG hN]

theorem idx_initialSegmentSubset_le {N' i : ℕ} (hi : i ≤ N') (s : Sub N' i) : TriangularCompoundMatrix.idx (SemistableCompatibility.initialSegmentSubset N' i hi) ≤ TriangularCompoundMatrix.idx s := by
  have := (BlockPositionCount.sum_initial_segment_le_of_strictMono Finset.univ (SemistableCompatibility.initialSegmentSubset N' i hi).1 s.1 (fun a : Fin N' => (a.val : ℤ))
    (fun a _ b _ hab => by show (a.val : ℤ) < b.val; exact_mod_cast hab) (Finset.subset_univ _)
    (fun u hu t _ htu => by rw [UnipotentCompoundMatrix.mem_initialSegmentSubset] at hu ⊢; exact lt_trans htu hu)
    (Finset.subset_univ _) (by rw [s.2, (SemistableCompatibility.initialSegmentSubset N' i hi).2])).1
  unfold TriangularCompoundMatrix.idx
  exact_mod_cast this

end
end TupleExponentialTriangular
end PeriodModule
end
