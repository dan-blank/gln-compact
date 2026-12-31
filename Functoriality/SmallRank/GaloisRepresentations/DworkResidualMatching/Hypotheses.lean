import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Statement
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.ChebotarevElement
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily
open PolarisedDeformation
structure BigMonodromyGoursat {N n u p l : ℕ} [Fact p.Prime] [Fact l.Prime] {jp : Qb →+* Ql p} {jl : Qb →+* Ql l}
    {Jp : Jac p jp} {Jl : Jac l jl} (Fp : Fam N n u p jp Jp) (Fl : Fam N n u l jl Jl) : Prop where
  rat : ∃ Y : GL (Fin n) (kl p), ∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
    C.Fix p ((μ : kl p) • (Y⁻¹.val * (Fp.rhob g).val * Y.val))
  sl : ∃ Y : GL (Fin n) (kl p), (∀ g, ScalesParameterByRootOfUnity N n u g → ∃ μ : (kl p)ˣ,
    C.Fix p ((μ : kl p) • (Y⁻¹.val * (Fp.rhob g).val * Y.val))) ∧
    ∀ A : GL (Fin n) (kl p), C.Fix p A.val → A.val.det = 1 → ∃ g, Geo g ∧
      C.inn (Fp.rhob g).val = C.inn (Y.val * A.val * Y⁻¹.val)
  goursat_joint_surjective : ∀ g₁ g₂, Geo g₁ → Geo g₂ → ∃ h, Geo h ∧ C.inn (Fp.rhob h).val = C.inn (Fp.rhob g₁).val ∧
    C.inn (Fl.rhob h).val = C.inn (Fl.rhob g₂).val
  irreducible_mod_p : ∀ M : Matrix (Fin n) (Fin n) (kl p), (∀ g, Geo g → M * (Fp.rhob g).val = (Fp.rhob g).val * M) →
    ∃ a : kl p, M = a • 1
  irreducible_mod_l : ∀ M : Matrix (Fin n) (Fin n) (kl l), (∀ g, Geo g → M * (Fl.rhob g).val = (Fl.rhob g).val * M) →
    ∃ a : kl l, M = a • 1
  residual_irreducible_at_p : ∀ V : Submodule (kl p) (Fin n → kl p), (∀ g, Geo g → ∀ v ∈ V, (Fp.rhob g).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤
  residual_irreducible_at_ell : ∀ V : Submodule (kl l) (Fin n → kl l), (∀ g, Geo g → ∀ v ∈ V, (Fl.rhob g).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤
def FermatFibreLocalMatch {N n u p : ℕ} [Fact p.Prime] {jp : Qb →+* Ql p} {Jp : Jac p jp} (Fp : Fam N n u p jp Jp) (L : Fld)
    (D : Set (Ideal Zb)) (c : Qb) (ρb : Rep n (kl p)) : Prop :=
  ∀ P ∈ D, ∃ (Y : GL (Fin n) (kl p)) (μ : G → (kl p)ˣ), (∀ g ∈ Ine P ⊓ Gal L, μ g = 1) ∧
    ∀ g ∈ loc L P, (red (Fp.R c 0) g).val = Y.val * ((μ g : kl p) • (ρb g).val) * Y⁻¹.val
structure ResidualRepHypotheses (N n p : ℕ) [Fact p.Prime] (L : Fld) (ρb : Rep n (kl p)) : Prop where
  hom : IsHom (Gal L) ρb
  sm : Sm (Gal L) ρb
  fix : ∃ (ρ₀ : Rep n (kl p)) (χ : G → (kl p)ˣ), IsHom (Gal L) ρ₀ ∧ (∀ g ∈ Gal L, C.Fix p (ρ₀ g).val) ∧
    ∀ g ∈ Gal L, (ρb g).val = (χ g : kl p) • (ρ₀ g).val
  irr : Irr (Gal L) ρb
  pol : ∀ s ∈ Gal (kp L), s ∉ Gal L → ∃ Jm : GL (Fin n) (kl p), ∀ g ∈ Gal L, ∀ b : ZMod p, ActsOnRootsOfUnityByPow p g b →
    ((b.val : ℕ) : kl p) ^ (N - 2) • (ρb (s * g * s⁻¹)).val = Jm.val * ((ρb g)⁻¹.val)ᵀ * Jm⁻¹.val
end DworkFamily
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DworkFamily.C.InnerActionGeometricSubgroup
variable {n : ℕ} {K : Type} [Field K]

lemma val_smul (c : Kˣ) (A : GL (Fin n) K) : (c • A).val = (c : K) • A.val := rfl

lemma innerAut_eq_of_eq_units_smul (A B : GL (Fin n) K) (c : Kˣ) (h : A.val = (c : K) • B.val) :
    DworkFamily.C.inn A.val = DworkFamily.C.inn B.val := by
  have hA : A = c • B := Units.ext h
  have hinv : A⁻¹ = c⁻¹ • B⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext
    rw [Units.val_mul, val_smul, h, Units.val_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Units.mul_inv, one_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  funext Z
  unfold DworkFamily.C.inn
  rw [← Matrix.coe_units_inv, ← Matrix.coe_units_inv, hinv, val_smul, h, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, smul_smul, Units.inv_mul, one_smul]

lemma conj_smul (X R A : GL (Fin n) K) (c : Kˣ) (h : X * R * X⁻¹ = c • A) :
    R.val = (c : K) • (X⁻¹ * A * X).val := by
  have e : R = X⁻¹ * (X * R * X⁻¹) * X := by group
  have e2 := congrArg Units.val e
  rw [h] at e2
  rw [e2, Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, val_smul, Matrix.mul_smul,
    Matrix.smul_mul]

lemma transv_rat (q : ℕ) (hq : q ≠ 0) (i j : Fin n) (hij : i ≠ j) (a b : Fin n) :
    (1 + Matrix.single i j 1 : Matrix (Fin n) (Fin n) K) a b ^ q =
      (1 + Matrix.single i j 1 : Matrix (Fin n) (Fin n) K) a b := by
  by_cases h : a = i ∧ b = j
  · obtain ⟨rfl, rfl⟩ := h
    simp [Matrix.one_apply_ne hij]
  · have h0 : Matrix.single i j (1 : K) a b = 0 := by
      rw [Matrix.single_apply_of_ne]
      intro h'
      exact h ⟨h'.1.symm, h'.2.symm⟩
    rw [Matrix.add_apply, h0, add_zero]
    by_cases hab : a = b
    · subst hab
      simp
    · simp [Matrix.one_apply_ne hab, hq]

lemma scal_of (q : ℕ) (hq : q ≠ 0) (X : GL (Fin n) K) (Z : Matrix (Fin n) (Fin n) K)
    (H : ∀ h : GL (Fin n) K, DworkFamily.M.HasFrobeniusFixedEntries q h → h.val.det = 1 → ∃ (c : Kˣ) (B : GL (Fin n) K),
      X * B * X⁻¹ = c • h ∧ Z * B.val = B.val * Z) : ∃ a : K, Z = a • 1 := by
  have hXX : (X⁻¹).val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hXX' : X.val * (X⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  obtain ⟨W, hW⟩ : ∃ W, W = X.val * Z * (X⁻¹).val := ⟨_, rfl⟩
  have hcomm : Pairwise fun i j => Commute (Matrix.single i j (1 : K)) W := by
    intro i j hij
    have hdet : ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1).det = 1 :=
      Matrix.det_transvection_of_ne i j hij 1
    obtain ⟨c, B, hB, hZ⟩ := H (Matrix.GeneralLinearGroup.mkOfDetNeZero
      ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1) (by rw [hdet]; exact one_ne_zero))
      (fun a b => transv_rat q hq i j hij a b) hdet
    have hv : X.val * B.val * (X⁻¹).val =
        (c : K) • ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1) := congrArg Units.val hB
    have h1 : (X.val * B.val * (X⁻¹).val) * W = W * (X.val * B.val * (X⁻¹).val) := by
      rw [hW]
      calc X.val * B.val * (X⁻¹).val * (X.val * Z * (X⁻¹).val)
          = X.val * B.val * ((X⁻¹).val * X.val) * Z * (X⁻¹).val := by simp only [mul_assoc]
        _ = X.val * (Z * B.val) * (X⁻¹).val := by rw [hXX, hZ]; simp only [mul_assoc, mul_one]
        _ = X.val * Z * ((X⁻¹).val * X.val) * B.val * (X⁻¹).val := by
            rw [hXX]; simp only [mul_assoc, mul_one]
        _ = X.val * Z * (X⁻¹).val * (X.val * B.val * (X⁻¹).val) := by simp only [mul_assoc]
    rw [hv, Matrix.smul_mul, Matrix.mul_smul] at h1
    have h2 := smul_right_injective (Matrix (Fin n) (Fin n) K) c.ne_zero h1
    rw [add_mul, mul_add, one_mul, mul_one] at h2
    exact add_left_cancel h2
  obtain ⟨a, ha⟩ := Matrix.mem_range_scalar_of_commute_single hcomm
  refine ⟨a, ?_⟩
  have e : Z = (X⁻¹).val * W * X.val := by
    rw [hW]
    calc Z = ((X⁻¹).val * X.val) * Z * ((X⁻¹).val * X.val) := by rw [hXX, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  have hs : W = a • 1 := by
    rw [← ha]; ext x y; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
  rw [e, hs, Matrix.mul_smul, Matrix.smul_mul, mul_one, hXX]

lemma irr_of (hn : 2 ≤ n) (q : ℕ) (hq : q ≠ 0) (X : GL (Fin n) K) (V : Submodule K (Fin n → K))
    (H : ∀ h : GL (Fin n) K, DworkFamily.M.HasFrobeniusFixedEntries q h → h.val.det = 1 → ∃ (c : Kˣ) (B : GL (Fin n) K),
      X * B * X⁻¹ = c • h ∧ ∀ v ∈ V, B.val *ᵥ v ∈ V) : V = ⊥ ∨ V = ⊤ := by
  have hXX : (X⁻¹).val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  obtain ⟨W, hW⟩ : ∃ W : Submodule K (Fin n → K), ∀ w, w ∈ W ↔ (X⁻¹).val *ᵥ w ∈ V :=
    ⟨V.comap (Matrix.mulVecLin (X⁻¹).val), fun w => by
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply]⟩
  have hE : ∀ i j, i ≠ j → ∀ w ∈ W, (Pi.single i (w j) : Fin n → K) ∈ W := by
    intro i j hij w hw
    have hdet : ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1).det = 1 :=
      Matrix.det_transvection_of_ne i j hij 1
    obtain ⟨c, B, hB, hV⟩ := H (Matrix.GeneralLinearGroup.mkOfDetNeZero
      ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1) (by rw [hdet]; exact one_ne_zero))
      (fun a b => transv_rat q hq i j hij a b) hdet
    have hv : X.val * B.val * (X⁻¹).val =
        (c : K) • ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1) := congrArg Units.val hB
    have h1 := hV _ ((hW w).1 hw)
    have hc : (c : K) ≠ 0 := c.ne_zero
    have e : ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1) *ᵥ w =
        (c : K)⁻¹ • (X.val *ᵥ (B.val *ᵥ ((X⁻¹).val *ᵥ w))) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hv, Matrix.smul_mulVec, smul_smul,
        inv_mul_cancel₀ hc, one_smul]
    have e2 : (X⁻¹).val *ᵥ (((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1) *ᵥ w) =
        (c : K)⁻¹ • (B.val *ᵥ ((X⁻¹).val *ᵥ w)) := by
      rw [e, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hXX, Matrix.one_mulVec]
    have h2 : ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1) *ᵥ w ∈ W := by
      rw [hW, e2]
      exact V.smul_mem _ h1
    have h3 : (Pi.single i (w j) : Fin n → K) =
        ((1 : Matrix (Fin n) (Fin n) K) + Matrix.single i j 1) *ᵥ w - w := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, add_sub_cancel_left]
      ext a
      by_cases ha : a = i
      · subst ha
        simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
      · simp [Matrix.mulVec, dotProduct, ha, Ne.symm ha]
    rw [h3]
    exact W.sub_mem h2 hw
  by_cases hW0 : W = ⊥
  · left
    rw [eq_bot_iff]
    intro v hv
    have h1 : X.val *ᵥ v ∈ W := by
      rw [hW, Matrix.mulVec_mulVec, hXX, Matrix.one_mulVec]
      exact hv
    rw [hW0, Submodule.mem_bot] at h1
    have h2 : (X⁻¹).val *ᵥ (X.val *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, hXX, Matrix.one_mulVec]
    rw [Submodule.mem_bot, ← h2, h1, Matrix.mulVec_zero]
  · right
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hw0
    have hj' : w j ≠ 0 := hj
    have sm : ∀ (k : Fin n) (a : K), (Pi.single k a : Fin n → K) = a • (Pi.single k 1 : Fin n → K) := by
      intro k a
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    have hs : ∀ i, i ≠ j → (Pi.single i 1 : Fin n → K) ∈ W := by
      intro i hij
      have h1 := W.smul_mem (w j)⁻¹ (hE i j hij w hw)
      rwa [sm i (w j), smul_smul, inv_mul_cancel₀ hj', one_smul] at h1
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, i ≠ j := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      exact exists_ne j
    have hall : ∀ k, (Pi.single k 1 : Fin n → K) ∈ W := by
      intro k
      by_cases hk : k = j
      · subst hk
        have h1 := hE k i₀ hi₀.symm _ (hs i₀ hi₀)
        rwa [Pi.single_eq_same] at h1
      · exact hs k hk
    have hT : ∀ x, x ∈ W := by
      intro x
      rw [← Finset.univ_sum_single x]
      refine W.sum_mem fun k _ => ?_
      rw [sm]
      exact W.smul_mem _ (hall k)
    rw [eq_top_iff]
    intro v _
    have h1 := (hW (X.val *ᵥ v)).1 (hT _)
    rwa [Matrix.mulVec_mulVec, hXX, Matrix.one_mulVec] at h1

end DworkFamily.C.InnerActionGeometricSubgroup

namespace DworkFamily
open DworkFamily.C.InnerActionGeometricSubgroup

lemma C.InnerActionGeometricSubgroup.geo_mul {g h : GK} (hg : Geo g) (hh : Geo h) : Geo (g * h) := by
  refine ⟨fun x => ?_, ?_⟩
  · show g (h (kc x)) = _
    rw [hh.1 x]
    exact hg.1 _
  · show g (h tt) = tt
    rw [hh.2, hg.2]

lemma C.InnerActionGeometricSubgroup.geo_inv {g : GK} (hg : Geo g) : Geo g⁻¹ := by
  refine ⟨fun x => ?_, ?_⟩
  · have e : g (kc x) = kc x := hg.1 x
    show g.symm (kc x) = _
    rw [RingEquiv.symm_apply_eq, show ((1 : G) x) = x from rfl, e]
  · show g.symm tt = tt
    rw [RingEquiv.symm_apply_eq, hg.2]

end DworkFamily

end
end
