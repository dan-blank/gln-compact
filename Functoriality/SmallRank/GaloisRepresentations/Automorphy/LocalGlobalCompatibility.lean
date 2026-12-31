import Functoriality.SmallRank.GaloisRepresentations.Automorphy.BaseChangeLifting
import Functoriality.SmallRank.Statements.AutomorphicRepresentations.PadicHodgeTheory
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.CyclicCharacter
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime]
theorem unr_shift {L : SymmetricPowerDeduction.Loc} {φ : L.Par} {c} : Unr (shift c φ) ↔ Unr φ :=
  Multiset.forall_mem_map_iff
theorem cyclotomicTwist_zero (R : Rep m (Ql l)) : twE R 0 = R := funext fun g => Units.ext (by simp [cyclotomicTwist_val₃])
theorem exists_ext (k : Fld) {L : Type} [Field L] [IsAlgClosed L] (τ : k →+* L) :
    ∃ j : Qb →+* L, j.comp (algebraMap k Qb) = τ := by
  let _ := τ.toAlgebra
  let j : Qb →ₐ[k] L := IsAlgClosed.lift
  exact ⟨j.toRingHom, RingHom.ext fun x => j.commutes x⟩
set_option linter.unusedSectionVars false
variable (K : GaloisRepresentationFacts) (P : GalP) (D : T.WeilDeligneFacts) (Q : PadicHodgeFacts)
include K in
theorem twistedParam_eq_shift (π : FC m) (R hR) : π.normalizedTwistParameter R hR = shift ((1 - (m : ℝ)) / 2) (π.par R hR) :=
  (K.parOps m (π.pt R hR) π.π).2.2.2.1
include K in
theorem sph_iff (π : FC m) (R hR) : (π.loc R hR).Sph ↔ Unr (π.par R hR) :=
  (K.parOps m (π.pt R hR) π.π).2.2.2.2.2.1
include K P D
theorem unr_ne (hm : 0 < m) (π : C9 m) (h : (automorphicGaloisModel m).Pol π) (l : ℕ) [Fact l.Prime] (ι) (R : Ideal Zb)
    (hR : R.IsMaximal) (hl : (l : Zb) ∉ R) : (automorphicGaloisModel m).unr π R ↔ Unram π.1.k R (gen (π.1.r l ι)) := by
  have g := isGaloisRep_of_polarized K P hm h l ι
  have := D.unr l m (π.1.pt R hR) ι _ hl ((isRep_genericFibre g.rep).mono inf_le_right)
  rw [g.ne R hR hl, twistedParam_eq_shift K, unr_shift, ← sph_iff K] at this
  exact ⟨fun h => this.1 h.2, fun h => ⟨hR, this.2 h⟩⟩
include Q
theorem pcr_iff_forall_par_eq_zero (hm : Odd m) {π : FC m} (h : π.Pol) (l : ℕ) [Fact l.Prime] (ι) (R hR) (hl : (l : Zb) ∈ R) :
    phD.IsPotentiallyCrystalline₂ π.k R (π.r l ι) ↔ ∀ a ∈ π.par R hR, a.1.2 = 0 := by
  obtain ⟨V, hV, e⟩ := P.b2 m π l ι R hR hm h hl
  refine ((Q.wd_cris m l _ R _ V hV).1.trans (D.n0 l m (π.pt R hR) ι V).1).trans ?_
  rw [e, twistedParam_eq_shift K]
  exact Multiset.forall_mem_map_iff
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime]
theorem ch1 (hm : 0 < m) {H : Subgroup G} {θ : G → (Ol l)ˣ} (h : IsRep H (TensorProductLifting.dg (n := m) fun _ => θ)) :
    IsRep H (TensorProductLifting.dg (n := 1) fun _ => θ) := TensorProductLifting.isRep_diagonalCharacters_iff.2 fun _ => TensorProductLifting.isRep_diagonalCharacters_iff.1 h ⟨0, hm⟩
theorem unramifiedAlmostEverywhere_character (C : WeilDeligneTheory.T.ChrFin 1) {k : Fld} (fd : FiniteDimensional ℚ k) {θ : G → (Ol l)ˣ}
    (h : IsRep (Gal k) (TensorProductLifting.dg (n := 1) fun _ => θ)) : UnrAE k (gen (TensorProductLifting.dg (n := 1) fun _ => θ)) := by
  obtain ⟨N, fN, hN⟩ := C l k θ fd h
  obtain ⟨n, hn⟩ := ram_bound fN
  refine ⟨insert l (Finset.range (n + 1)), fun R hR o g hg => ?_⟩
  obtain ⟨p, hp, hpR⟩ := exists_prime_under R
  have : n < p := by
    by_contra h
    exact o p (by simp; omega) hp hpR
  have := hN R hR (o l (by simp) Fact.out) g ⟨hg.1, hn p hp this R hR hpR hg.1⟩
  simp [gen, TensorProductLifting.diagonalCharacters_eq_one_iff.2 fun _ => this]
theorem tw_val {A : Type} [CommRing A] (R : Rep m A) (θ : G → Aˣ) (g : G) :
    (TensorProductLifting.tw R θ g).val = (θ g : A) • (R g).val := by
  simp [TensorProductLifting.tw, TensorProductLifting.diagonalCharacters_val₂, ← Matrix.smul_eq_diagonal_mul]
theorem gen_tw (R : Rep m (Ol l)) (θ : G → (Ol l)ˣ) (g : G) :
    (gen (TensorProductLifting.tw R θ) g).val = ((θ g : Ol l) : Ql l) • (gen R g).val := by
  ext i j; simp [gen, tw_val]
theorem rep_tw {H : Subgroup G} {R : Rep m (Ol l)} {θ : G → (Ol l)ˣ} (h : IsRep H R) (c : TensorProductLifting.IsCh H θ) :
    IsRep H (TensorProductLifting.tw R θ) :=
  ⟨fun a ha b hb => Units.ext (by
    rw [Units.val_mul, tw_val, tw_val, tw_val, h.1 a ha b hb, c.1 a ha b hb, Units.val_mul, Units.val_mul,
      smul_mul_smul_comm]), by simp only [gen_tw]; exact c.2.smul h.2⟩
theorem proj_formula {A : Type} [CommRing A] {L M : Fld} {σ : Fin m → G} (hσ : ∀ j, σ j ∈ Gal L)
    {R w : Rep m A} {θ : G → Aˣ} (hR : IsHom (Gal L) R) (hw : TensorProductLifting.IsInd L M σ θ w) :
    ∃ X : GL (Fin (m * m)) A, IsIndN L M σ (TensorProductLifting.tw R θ) fun g => X * TensorProductLifting.tens R w g * X⁻¹ := by
  let B : (Fin m → GL (Fin m) A) → Matrix (Fin (m * m)) (Fin (m * m)) A := fun a =>
    Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.blockDiagonal fun i => (a i).val)
  have hB : ∀ a b, B a * B b = B (a * b) := fun a b => by
    simp [B, Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
  have h1 : B 1 = 1 := by
    have : (fun i : Fin m => ((1 : Fin m → GL (Fin m) A) i).val) = 1 := rfl
    simp only [B, this, Matrix.blockDiagonal_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  let s : Fin m → GL (Fin m) A := fun i => R (σ i)
  refine ⟨⟨B s⁻¹, B s, by rw [hB, inv_mul_cancel, h1], by rw [hB, mul_inv_cancel, h1]⟩, fun g hg a i b j => ?_⟩
  have e : (TensorProductLifting.tens R w g).val = Matrix.reindex finProdFinEquiv finProdFinEquiv
      (Matrix.kroneckerMap (· * ·) (R g).val (w g).val) := rfl
  show (B s⁻¹ * (TensorProductLifting.tens R w g).val * B s) _ _ = _
  have : (B s⁻¹ * (TensorProductLifting.tens R w g).val * B s) (finProdFinEquiv (a, i)) (finProdFinEquiv (b, j)) =
      ((s i)⁻¹.val * (R g).val * (s j).val) a b * (w g).val i j := by
    simp only [B, e, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_apply,
      Equiv.symm_apply_apply]
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [this, hw g hg, tw_val, hR _ (mul_mem (inv_mem (hσ i)) hg) _ (hσ j), hR _ (inv_mem (hσ i)) _ hg,
    hR.inv (hσ i)]
  split_ifs <;> simp [s, mul_comm]
variable (K : GaloisRepresentationFacts) (P : GalP) (D : T.WeilDeligneFacts) (Q : PadicHodgeFacts)
include K P Q
include D
theorem lev (sy : ∀ k R (a b : Rep m (Ol l)), LocalLiftingRing.simB phD m l k R a b → LocalLiftingRing.simB phD m l k R b a)
    (hm : Odd m) (F E₀ : Fld) (ι) (π : C9 m) (T : Finset (Ideal Zb)) (ρ : Ideal Zb → Rep m (Ol l))
    (h : (automorphicGaloisModel m).RC F E₀ π) (u : ∀ R : Ideal Zb, R.IsMaximal → Ine R ⊓ Gal F ≤ Gal E₀)
    (hl : 2 * (m + 1) < l) (z : NoZeta l (F ⊔ E₀))
    (pd : ∀ R : Ideal Zb, R.IsMaximal → (l : Zb) ∈ R → LocalLiftingRing.pd phD m l (F ⊔ E₀) R (π.1.r l ι))
    (i : Irr (Gal (F ⊔ E₀) ⊓ Gal (cyc l)) (red (π.1.r l ι)))
    (t1 : ∀ R ∈ T, R.IsMaximal ∧ SplitAt R F E₀) (t2 : ∀ R ∈ T, ∀ R' ∈ T, Same F R R' → R = R')
    (t3 : ∀ R : Ideal Zb, R.IsMaximal → ((l : Zb) ∈ R ∨ ¬ (automorphicGaloisModel m).unr π R) → ∃ R' ∈ T, Same F R' R)
    (t4 : ∀ R ∈ T, IsRep (loc (F ⊔ E₀) R) (ρ R) ∧ Iso (loc (F ⊔ E₀) R) (red (ρ R)) (red (π.1.r l ι)) ∧
      ((l : Zb) ∈ R → LocalLiftingRing.pd phD m l (F ⊔ E₀) R (ρ R))) :
    ∃ π' : C9 m, (automorphicGaloisModel m).RC F E₀ π' ∧ Iso (Gal (F ⊔ E₀)) (red (π'.1.r l ι)) (red (π.1.r l ι)) ∧
      (∀ R : Ideal Zb, R.IsMaximal → (∀ R' ∈ T, ¬ Same F R' R) → (automorphicGaloisModel m).unr π' R) ∧
      ∀ R ∈ T, LocalLiftingRing.simB phD m l (F ⊔ E₀) R (π'.1.r l ι) (ρ R) := by
  obtain ⟨hF, hE, hk, rc⟩ := (rc_iff K).1 h
  obtain ⟨π', hk', rc', e, un, s⟩ := P.changeOfWeightAndLevel₂ m F E₀ l ι π.1 T ρ hm.pos hF hE hl z hk rc
    (fun R hR hl => ⟨(pcr_iff_forall_par_eq_zero K P D Q hm (.inl rc) l ι R hR hl).1 (by
      obtain ⟨-, -, -, -, ⟨k', a, b, c⟩, -⟩ := pd R hR hl
      exact ⟨k', hk ▸ a, b, c.1⟩), hk ▸ pd R hR hl⟩) i t1 t2 (fun R hR n => by
      have n1 : (l : Zb) ∉ R := fun h => (t3 R hR (.inl h)).elim fun R' h => n R' h.1 h.2
      have n2 : (automorphicGaloisModel m).unr π R := by
        by_contra h; exact (t3 R hR (.inr h)).elim fun R' h => n R' h.1 h.2
      exact ⟨n1, hk ▸ ((unr_ne K P D hm.pos π (.inl ⟨_, _, h⟩) l ι R hR n1).1 n2).red, u R hR⟩) t4
  exact ⟨⟨π', rc'.2.1⟩, (rc_iff K).2 ⟨hF, hE, hk', rc'⟩, e, fun R hR n => ⟨hR, un R hR n⟩,
    fun R hR => sy _ _ _ _ (s R hR)⟩
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
noncomputable section
set_option linter.unusedSectionVars false
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {m l : ℕ} [Fact l.Prime]
section
variable {F : Type} [Field F] [NumberField F]
theorem isConj_refl (π : Cusp F (Fin m)) : IsConj (RingEquiv.refl F) π π :=
  ⟨ContinuousMulEquiv.refl _, ⟨fun _ => rfl, RingEquiv.refl _, continuous_id, fun _ => rfl, fun _ => rfl⟩,
    (Submodule.map_id _).symm⟩
theorem isConj_cuspConj (B : Bas) (π : Cusp F (Fin m)) (σ : F ≃+* F) : IsConj σ (π.cj σ) π := by
  have h := ((B.conj F F σ m).2 π).exists
  rw [Cusp.cj, dif_pos h]; exact h.choose_spec
theorem weight_of_embeddingParam_eq (K : GaloisRepresentationFacts) {F' : Type} [Field F'] [NumberField F'] {π : Cusp F (Fin m)} {π' : Cusp F' (Fin m)}
    (f : (F' →+* ℂ) → (F →+* ℂ)) (h : ∀ τ, pz (π'.parameterAtEmbedding τ) = pz (π.parameterAtEmbedding (f τ))) {a} (w : π.Wt a) :
    π'.Wt fun τ => a (f τ) := fun τ => ⟨(w _).1, by
  rw [((K.wtOps F' m π').1 τ).1, h, ← ((K.wtOps F m π).1 _).1, (w _).2]⟩
end
theorem max_smul (g : G) {R : Ideal Zb} (h : R.IsMaximal) : (g • R).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb g)
variable (K : GaloisRepresentationFacts) (B : Bas)
include K B
variable (D : T.WeilDeligneFacts)
include D
variable (P : GalP)
include P
end AutomorphicRepresentationsGL
end
end
