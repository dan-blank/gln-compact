import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.RationalTransvections
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Functoriality.SmallRank.GroupTheory.LarsenPink.TriangularNilpotentMatrices
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix

noncomputable section
namespace DworkFamily.F.Fr
open DworkFamily.R

section basic
variable {n : ℕ} {K : Type} [Field K]

def zc (M : Mat n K) (v : Fin n → K) : Mat n K := Matrix.of fun i t => ((M ^ t.val) *ᵥ v) i

def HasCyclicVectorScalarPower (M : Mat n K) : Prop := ∃ (v : Fin n → K) (a : K), (M ^ n) *ᵥ v = a • v ∧ (zc M v).det ≠ 0

def CyclicShiftMatrix₂ (n : ℕ) (K : Type) [Field K] : Mat n K := Matrix.of fun s t => if s.val = (t.val + 1) % n then 1 else 0

end basic

section fix
variable {n p f : ℕ} {K : Type} [Field K] [Fact p.Prime] [CharP K p]

lemma fix_iff (M : Mat n K) : C.Fix (p ^ f) M ↔ (iterateFrobenius K p f).mapMatrix M = M := by
  constructor
  · intro h; ext i j; simpa [iterateFrobenius_def] using h i j
  · intro h i j
    have := congrFun (congrFun h i) j
    simpa [iterateFrobenius_def] using this

lemma fix_mul {A B : Mat n K} (a : C.Fix (p ^ f) A) (b : C.Fix (p ^ f) B) : C.Fix (p ^ f) (A * B) := by
  rw [fix_iff] at *; rw [map_mul, a, b]

lemma fix_one : C.Fix (p ^ f) (1 : Mat n K) := by
  rw [fix_iff, map_one]

omit [Fact p.Prime] [CharP K p] in
lemma fix_smul {A : Mat n K} (a : C.Fix (p ^ f) A) {c : K} (hc : c ^ (p ^ f) = c) : C.Fix (p ^ f) (c • A) := by
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, hc, a i j]

lemma fix_det {A : Mat n K} (a : C.Fix (p ^ f) A) : A.det ^ (p ^ f) = A.det := by
  have := RingHom.map_det (iterateFrobenius K p f) A
  rw [(fix_iff A).1 a, iterateFrobenius_def] at this
  exact this

lemma fix_inv (A : GL (Fin n) K) (a : C.Fix (p ^ f) A.val) : C.Fix (p ^ f) A⁻¹.val := by
  rw [fix_iff] at *
  have h1 : A.val * A⁻¹.val = 1 := by simp
  have h2 := congrArg (iterateFrobenius K p f).mapMatrix h1
  rw [map_mul, map_one, a] at h2
  have := D.inv_val_of A _ h2
  exact this.symm

end fix
end DworkFamily.F.Fr
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace H
variable {n : ℕ} {K : Type} [Field K]

theorem inn_comp_inn (A B : GL (Fin n) K) : C.inn A.val ∘ C.inn B.val = C.inn (A * B).val := by
  funext M
  show C.inn A.val (C.inn B.val M) = _
  rw [C.ProjectiveNormaliserDeterminant.innerAut_val_apply, C.ProjectiveNormaliserDeterminant.innerAut_val_apply, C.ProjectiveNormaliserDeterminant.innerAut_val_apply, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_assoc]

end H

end DworkFamily.R
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix

noncomputable section
namespace DworkFamily.F.Fr
open DworkFamily.R

section mono
variable {n : ℕ} {K : Type} [Field K]

theorem mono (hn : n.Prime) (j : ℕ) (j0 : 0 < j) (jn : j < n) (M : Mat n K)
    (h : ∀ m : Fin n, ∃ c : K, c ≠ 0 ∧ M *ᵥ Pi.single m 1 =
      c • Pi.single (⟨(m.val + j) % n, Nat.mod_lt _ hn.pos⟩ : Fin n) 1) : HasCyclicVectorScalarPower M := by
  have hp := hn.pos
  let τ : ℕ → Fin n := fun t => ⟨(t * j) % n, Nat.mod_lt _ hp⟩
  have claim : ∀ t : ℕ, ∃ b : K, b ≠ 0 ∧ (M ^ t) *ᵥ Pi.single (τ 0) 1 = b • Pi.single (τ t) 1 := by
    intro t
    induction t with
    | zero => exact ⟨1, one_ne_zero, by rw [pow_zero, Matrix.one_mulVec, one_smul]⟩
    | succ t ih =>
      obtain ⟨b, b0, e⟩ := ih
      obtain ⟨c, c0, e'⟩ := h (τ t)
      refine ⟨c * b, mul_ne_zero c0 b0, ?_⟩
      have hτ : (⟨((τ t).val + j) % n, Nat.mod_lt _ hp⟩ : Fin n) = τ (t + 1) := by
        apply Fin.ext
        simp only [τ, Nat.add_mul, one_mul, Nat.mod_add_mod]
      rw [pow_succ', ← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul, e', hτ, smul_smul, mul_comm]
  choose b b0 hb using claim
  have ht : τ n = τ 0 := Fin.ext (by simp [τ])
  refine ⟨Pi.single (τ 0) 1, b n, by rw [hb n, ht], ?_⟩
  have inj : Function.Injective (fun t : Fin n => τ t.val) := by
    intro s t e
    have e1 : (s.val * j) % n = (t.val * j) % n := congrArg Fin.val e
    have co : Nat.gcd n j = 1 := (Nat.Prime.coprime_iff_not_dvd hn).2 fun d => by
      have := Nat.le_of_dvd j0 d; omega
    have e2 : s.val ≡ t.val [MOD n] := Nat.ModEq.cancel_right_of_coprime co e1
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt e2 s.2 t.2)
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)
  have hz : zc M (Pi.single (τ 0) 1) = (diagonal fun t : Fin n => b t.val).submatrix e.symm id := by
    ext i t
    have : e t = τ t.val := rfl
    simp only [zc, Matrix.of_apply, hb, Pi.smul_apply, Matrix.submatrix_apply, id, diagonal_apply]
    by_cases c : e.symm i = t
    · subst c
      have : τ (e.symm i).val = i := by rw [← this]; simp
      simp [this]
    · have c' : i ≠ τ t.val := fun x => c (by rw [x, ← this]; simp)
      simp [c, c', Pi.single_apply]
  rw [hz, Matrix.det_permute, det_diagonal]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun i _ => b0 _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign e.symm) with h | h <;> simp [h]

def sg (n : ℕ) [NeZero n] : Equiv.Perm (Fin n) := Equiv.addRight 1

lemma cyclicShiftMatrix_eq_permMatrix (n : ℕ) [NeZero n] : CyclicShiftMatrix₂ n K = ((sg n)⁻¹).permMatrix K := by
  ext s t
  have : ((sg n)⁻¹ s = t) ↔ s.val = (t.val + 1) % n := by
    rw [Equiv.Perm.inv_eq_iff_eq, sg, Equiv.coe_addRight, Fin.ext_iff, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  by_cases c : s.val = (t.val + 1) % n
  · have c' := this.2 c
    simp [CyclicShiftMatrix₂, c, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, c']
  · have c' := fun x => c (this.1 x)
    simp [CyclicShiftMatrix₂, c, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    exact c'

open scoped Fin.NatCast Fin.CommRing in
lemma sg_pow_eq_one (n : ℕ) [NeZero n] : sg n ^ n = 1 := by
  have h : ∀ (t : ℕ) (i : Fin n), (sg n ^ t) i = i + (t : Fin n) := by
    intro t i
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, sg, Equiv.coe_addRight, Nat.cast_succ]
      exact add_assoc _ _ _
  ext i
  rw [h, Fin.natCast_self, add_zero]
  rfl

lemma det_cyclicShiftMatrix (n : ℕ) [NeZero n] (ho : Odd n) : (CyclicShiftMatrix₂ n K).det = 1 := by
  have h1 : Equiv.Perm.sign ((sg n)⁻¹) ^ n = 1 := by
    rw [← map_pow, inv_pow, sg_pow_eq_one, inv_one, map_one]
  have h2 : Equiv.Perm.sign ((sg n)⁻¹) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign ((sg n)⁻¹)) with h | h
    · exact h
    · rw [h, ho.neg_one_pow] at h1
      exact absurd h1 (by decide)
  rw [cyclicShiftMatrix_eq_permMatrix, Matrix.det_permutation, h2]
  simp

end mono
end DworkFamily.F.Fr
end
end
section

open scoped Matrix Classical commutatorElement MatrixGroups
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix

noncomputable section
namespace DworkFamily.F.Fr
open DworkFamily.R

section el
variable {n : ℕ} {K : Type} [Field K]

def pg (n : ℕ) [NeZero n] (K : Type) [Field K] (ho : Odd n) : GL (Fin n) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (CyclicShiftMatrix₂ n K) (by rw [det_cyclicShiftMatrix n ho]; exact one_ne_zero)

end el

end DworkFamily.F.Fr
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix

noncomputable section
namespace DworkFamily.F.Fr
open PolarisedDeformation DworkFamily DworkFamily.R

section fam
variable {N n u p : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {Jp : Jac p jp}

lemma zeroFibre_rootOfUnity_entries (Fp : Fam N n u p jp Jp) {e : ZMod N}
    (he : ∀ z : Qb, z ^ N = 1 → (gn (Fp.V0 1 z)).val = diagonal fun i : Fin n => jp z ^ (e * (u : ZMod N) ^ i.val).val)
    {w : Qb} (hw : w ^ N = 1) (i k : Fin n) :
    (((Fp.V0 1 w).val i k : Ol p) : Ql p) = if i = k then jp w ^ (e * (u : ZMod N) ^ i.val).val else 0 := by
  have := congrFun (congrFun (he w hw) i) k
  simpa [gn, diagonal_apply] using this

lemma root_res (hN : 0 < N) (hpN : ¬ p ∣ N) (x : Ol p) (h : x ^ N = 1) (hr : IsLocalRing.residue (Ol p) x = 1) : x = 1 := by
  by_contra hx
  have hc : CharP (kl p) p := AutomorphicRepresentationsGL.LB.char_kl
  have hs : ∑ t ∈ Finset.range N, x ^ t = 0 := by
    have := mul_neg_geom_sum x N
    rw [h, sub_self] at this
    have h1 : (1 - x) ≠ 0 := fun e => hx (sub_eq_zero.1 e).symm
    exact (mul_eq_zero.1 this).resolve_left h1
  have h2 := congrArg (IsLocalRing.residue (Ol p)) hs
  simp only [map_sum, map_pow, hr, one_pow, map_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
  exact hpN ((CharP.cast_eq_zero_iff (kl p) p N).1 h2)

end fam
end DworkFamily.F.Fr
end
end
