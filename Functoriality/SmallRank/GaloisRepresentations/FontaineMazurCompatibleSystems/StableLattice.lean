import Mathlib
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Defs
import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.ThorneLifting
section

open Matrix

noncomputable section
namespace DworkFamily.StableLatticeBoundedMonoid
variable {O K : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field K] {n : ℕ}

abbrev vf (f : O →+* K) (v : Fin n → O) : Fin n → K := fun i => f (v i)

def LL (f : O →+* K) (S : Set (Matrix (Fin n) (Fin n) K)) (c : O) : Submodule O (Fin n → O) :=
  Submodule.span O {w | ∃ s ∈ S, ∃ v : Fin n → O, vf f w = f c • (s *ᵥ vf f v)}

theorem vf_map_add (f : O →+* K) (v w : Fin n → O) : vf f (v + w) = vf f v + vf f w := by
  ext i; simp [vf]
theorem vf_map_smul (f : O →+* K) (a : O) (v : Fin n → O) : vf f (a • v) = f a • vf f v := by
  ext i; simp [vf]

theorem stable (f : O →+* K) {S : Set (Matrix (Fin n) (Fin n) K)} {c : O}
    (mul : ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S) (b : ∀ s ∈ S, ∀ i j, f c * s i j ∈ f.range)
    {s} (hs : s ∈ S) {w} (hw : w ∈ LL f S c) : ∃ w' ∈ LL f S c, vf f w' = s *ᵥ vf f w := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨t, ht, v, e⟩ := h
    choose a ha using b _ (mul s hs t ht)
    refine ⟨fun i => ∑ j, a i j * v j, Submodule.subset_span ⟨s * t, mul s hs t ht, v, ?_⟩, ?_⟩
    · ext i
      simp only [map_sum, map_mul, ha, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    · rw [e, mulVec_smul, mulVec_mulVec]
      ext i
      simp only [map_sum, map_mul, ha, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  | zero => exact ⟨0, Submodule.zero_mem _, by ext i; simp [vf, mulVec, dotProduct]⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', h1, e1⟩ := hx
    obtain ⟨y', h2, e2⟩ := hy
    exact ⟨x' + y', add_mem h1 h2, by rw [vf_map_add, vf_map_add, e1, e2, mulVec_add]⟩
  | smul a x _ hx =>
    obtain ⟨x', h1, e1⟩ := hx
    exact ⟨a • x', Submodule.smul_mem _ _ h1, by rw [vf_map_smul, vf_map_smul, e1, mulVec_smul]⟩

theorem c_mem (f : O →+* K) {S : Set (Matrix (Fin n) (Fin n) K)} (c : O) (one : 1 ∈ S) (v : Fin n → O) :
    c • v ∈ LL f S c :=
  Submodule.subset_span ⟨1, one, v, by rw [vf_map_smul, one_mulVec]⟩

theorem exists_lat (f : O →+* K) {S : Set (Matrix (Fin n) (Fin n) K)} {c : O} (hc : c ≠ 0) (one : 1 ∈ S)
    (mul : ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S) (b : ∀ s ∈ S, ∀ i j, f c * s i j ∈ f.range) :
    ∃ B : Matrix (Fin n) (Fin n) O, B.det ≠ 0 ∧ ∀ s ∈ S, ∃ A : Matrix (Fin n) (Fin n) O,
      s * B.map f = B.map f * A.map f := by
  obtain ⟨m, bs⟩ := Submodule.basisOfPid (Pi.basisFun O (Fin n)) (LL f S c)
  have h1 : m ≤ n := by
    have := Submodule.finrank_le (LL f S c)
    simpa [Module.finrank_eq_card_basis bs] using this
  have h2 : n ≤ m := by
    let ψ : (Fin n → O) →ₗ[O] LL f S c :=
      { toFun := fun v => ⟨c • v, c_mem f c one v⟩
        map_add' := fun v w => Subtype.ext (smul_add _ _ _)
        map_smul' := fun a v => Subtype.ext (smul_comm _ _ _) }
    have := LinearMap.finrank_le_finrank_of_injective (f := ψ) fun v w h =>
      smul_right_injective _ hc (congrArg Subtype.val h)
    simpa [Module.finrank_eq_card_basis bs] using this
  obtain rfl : m = n := le_antisymm h1 h2
  let B : Matrix (Fin m) (Fin m) O := Matrix.of fun i j => (bs j : Fin m → O) i
  have cl : ∀ v : Fin m → O, B *ᵥ v = ((∑ j, v j • bs j : LL f S c) : Fin m → O) := fun v => by
    ext i
    simp [B, mulVec, dotProduct, mul_comm]
  refine ⟨B, fun d => ?_, fun s hs => ?_⟩
  · obtain ⟨v, h0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 d
    rw [cl] at hv
    exact h0 (funext (Fintype.linearIndependent_iff.1 bs.linearIndependent v (Subtype.ext hv)))
  · choose w hw e using fun j => stable f mul b hs (bs j).2
    refine ⟨Matrix.of fun i j => bs.repr ⟨w j, hw j⟩ i, ?_⟩
    ext k j
    have t : w j k = (B *ᵥ fun i => bs.repr ⟨w j, hw j⟩ i) k := by
      rw [cl, bs.sum_repr]
    have := congrFun (e j) k
    simp only [vf] at this
    rw [t] at this
    simpa [B, vf, mul_apply, mulVec, dotProduct, map_sum] using this.symm
end DworkFamily.StableLatticeBoundedMonoid
end
end
section

namespace DworkFamily.St

theorem crys_iff : ∀ (p : ℕ) [Fact p.Prime] n H ρ, DworkFamily.St.IsCrystallineRep (p := p) (n := n) H ρ ↔ PadicHodge.Crys H ρ :=
  fun _ _ _ _ _ => Iff.rfl

theorem isDeRhamRep_iff : ∀ (p : ℕ) [Fact p.Prime] n H ρ, DworkFamily.St.IsDeRhamLocalRep (p := p) (n := n) H ρ ↔ PadicHodge.DeR H ρ :=
  fun _ _ _ _ _ => Iff.rfl

theorem hasHodgeTateWeights_iff₂ : ∀ (p : ℕ) [Fact p.Prime] n H ρ γ M,
    DworkFamily.St.HasHodgeTateWeightMultiset (p := p) (n := n) H ρ γ M ↔ PadicHodge.HasHT H ρ γ M :=
  fun _ _ _ _ _ _ _ => Iff.rfl

theorem isRepL_iff : ∀ (p : ℕ) [Fact p.Prime] n H ρ, DworkFamily.St.IsContinuousRepOnOpenSubgroup (p := p) (n := n) H ρ ↔ PadicHodge.IsRepL H ρ :=
  fun _ _ _ _ _ => Iff.rfl

end DworkFamily.St
end
section

open scoped TensorProduct Matrix
open DworkFamily.St

noncomputable section
namespace DworkFamily.SatakeParameterLemmas
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

section
variable {T : Type} [CommRing T] [Algebra (PadicAlgClosure p) T]

abbrev mT (T : Type) [CommRing T] [Algebra (PadicAlgClosure p) T] (X : Matrix (Fin n) (Fin n) (PadicAlgClosure p)) :
    Matrix (Fin n) (Fin n) T := X.map (algebraMap (PadicAlgClosure p) T)

theorem mT_map_mul (X Y : Matrix (Fin n) (Fin n) (PadicAlgClosure p)) : mT T (X * Y) = mT T X * mT T Y :=
  Matrix.map_mul (f := algebraMap (PadicAlgClosure p) T)

theorem matrixBaseChange_one : mT T (1 : Matrix (Fin n) (Fin n) (PadicAlgClosure p)) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem matrixBaseChange_inv_mul (X : GL (Fin n) (PadicAlgClosure p)) : mT T (X⁻¹).val * mT T X.val = 1 := by
  rw [← mT_map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, matrixBaseChange_one]

theorem mT_mul_mT_inv (X : GL (Fin n) (PadicAlgClosure p)) : mT T X.val * mT T (X⁻¹).val = 1 := by
  rw [← mT_map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, matrixBaseChange_one]

theorem map_matrixBaseChange (t : T →ₐ[PadicAlgClosure p] T) (X : Matrix (Fin n) (Fin n) (PadicAlgClosure p)) :
    (mT T X).map t = mT T X := by
  ext i j; simp [Matrix.map_apply]

theorem mT_eq_conj_of_eq_conj {a b : GL (Fin n) (PadicAlgClosure p)} {X : GL (Fin n) (PadicAlgClosure p)} (h : b = X * a * X⁻¹) :
    mT T b.val = mT T X.val * mT T a.val * mT T (X⁻¹).val := by
  rw [h, Units.val_mul, Units.val_mul, mT_map_mul, mT_map_mul]
end

section
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R (PadicAlgClosure p)] [Algebra R B]

theorem adm_conj (σ : Γ p → B →ₐ[R] B) {H : Subgroup (Γ p)} {ρ ρ' : LocalGaloisMatrixFunction p n} (X : GL (Fin n) (PadicAlgClosure p))
    (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) (ha : Adm σ H ρ) : Adm σ H ρ' := by
  obtain ⟨W, hW⟩ := ha
  refine ⟨Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgClosure p) (PadicAlgClosure p ⊗[R] B)) X * W, fun g hg => ?_⟩
  have hv : (Matrix.GeneralLinearGroup.map (algebraMap (PadicAlgClosure p) (PadicAlgClosure p ⊗[R] B)) X * W).val =
      mT _ X.val * W.val := rfl
  have hg' := hW g hg
  unfold act at hg' ⊢
  rw [hv]
  change mT _ (ρ' g).val * _ = _
  rw [mT_eq_conj_of_eq_conj (h g hg)]
  have h1 : (mT (PadicAlgClosure p ⊗[R] B) X.val * W.val).map (baseChangeAlgHom (σ g)) =
      mT _ X.val * W.val.map (baseChangeAlgHom (σ g)) := by
    have := Matrix.map_mul (L := mT (PadicAlgClosure p ⊗[R] B) X.val) (M := W.val)
      (f := ((baseChangeAlgHom (σ g)).toRingHom : _ →+* _))
    refine this.trans ?_
    congr 1
    exact map_matrixBaseChange (baseChangeAlgHom (σ g)) X.val
  rw [h1]
  calc _ = mT _ X.val * (mT _ (ρ g).val * (mT _ (X⁻¹).val * mT _ X.val) * W.val.map (baseChangeAlgHom (σ g))) := by
        simp only [Matrix.mul_assoc]
    _ = mT _ X.val * W.val := by
        rw [matrixBaseChange_inv_mul, Matrix.mul_one]
        congr 1

end

def hM (X : GL (Fin n) (PadicAlgClosure p)) : (Fin n → PadicAlgClosure p ⊗[ℚ_[p]] ℂ_[p]) ≃ₗ[PadicAlgClosure p] (Fin n → PadicAlgClosure p ⊗[ℚ_[p]] ℂ_[p]) :=
  LinearEquiv.ofLinearMap ((mT _ X.val).mulVecLin.restrictScalars (PadicAlgClosure p))
    ((mT _ (X⁻¹).val).mulVecLin.restrictScalars (PadicAlgClosure p))
    (LinearMap.ext fun v => by
      change mT _ X.val *ᵥ (mT _ (X⁻¹).val *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, mT_mul_mT_inv, Matrix.one_mulVec])
    (LinearMap.ext fun v => by
      change mT _ (X⁻¹).val *ᵥ (mT _ X.val *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, matrixBaseChange_inv_mul, Matrix.one_mulVec])

theorem hM_apply_eq_mulVec (X : GL (Fin n) (PadicAlgClosure p)) (x) : hM X x = mT _ X.val *ᵥ x := rfl

theorem hM_mem_hodgeTateSpace {H : Subgroup (Γ p)} {ρ ρ' : LocalGaloisMatrixFunction p n} {γ : Γ p} {i : ℤ} (X : GL (Fin n) (PadicAlgClosure p))
    (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) {x} (hx : x ∈ HodgeTateSpace H ρ γ i) : hM X x ∈ HodgeTateSpace H ρ' γ i := by
  refine ⟨fun g hg => ?_, fun a ha l => ?_⟩
  · have h1 := hx.1 g hg
    have h2 : (fun l => baseChangeAlgHom (σCa g) (hM X x l)) =
        mT _ X.val *ᵥ fun l => baseChangeAlgHom (σCa g) (x l) := by
      funext l
      have := RingHom.map_mulVec ((baseChangeAlgHom (σCa g)).toRingHom) (mT _ X.val) x l
      refine this.trans ?_
      rw [show (mT (PadicAlgClosure p ⊗[ℚ_[p]] ℂ_[p]) X.val).map ((baseChangeAlgHom (σCa g)).toRingHom) = mT _ X.val from
        map_matrixBaseChange (baseChangeAlgHom (σCa g)) X.val]
      rfl
    have h3 : (ρ' g).val.map (algebraMap (PadicAlgClosure p) (PadicAlgClosure p ⊗[ℚ_[p]] ℂ_[p])) = _ := mT_eq_conj_of_eq_conj (h g hg)
    rw [h2, h3, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, matrixBaseChange_inv_mul,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
    exact congrArg _ h1
  · have h1 := hx.2 a ha
    rw [hM_apply_eq_mulVec]
    simp only [Matrix.mulVec, dotProduct, Finset.smul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_smul_comm, h1 k, mul_left_comm]

theorem finrank_HT {H : Subgroup (Γ p)} {ρ ρ' : LocalGaloisMatrixFunction p n} (γ : Γ p) (i : ℤ) (X : GL (Fin n) (PadicAlgClosure p))
    (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) :
    Module.finrank (PadicAlgClosure p) (HodgeTateSpace H ρ' γ i) = Module.finrank (PadicAlgClosure p) (HodgeTateSpace H ρ γ i) := by
  have h' : ∀ g ∈ H, ρ g = X⁻¹ * ρ' g * X⁻¹⁻¹ := fun g hg => by rw [h g hg]; group
  have : (HodgeTateSpace H ρ γ i).map (hM X : _ →ₗ[PadicAlgClosure p] _) = HodgeTateSpace H ρ' γ i := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hM_mem_hodgeTateSpace X h hx
    · intro y hy
      refine ⟨hM X⁻¹ y, hM_mem_hodgeTateSpace X⁻¹ h' hy, ?_⟩
      change mT _ X.val *ᵥ (mT _ (X⁻¹).val *ᵥ y) = y
      rw [Matrix.mulVec_mulVec, mT_mul_mT_inv, Matrix.one_mulVec]
  rw [← this]
  exact LinearEquiv.finrank_map_eq (hM X) _

theorem hasHodgeTateWeights_conj {H : Subgroup (Γ p)} {ρ ρ' : LocalGaloisMatrixFunction p n} {γ : Γ p} {M : Multiset ℤ}
    (X : GL (Fin n) (PadicAlgClosure p)) (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) (ha : HasHodgeTateWeightMultiset H ρ γ M) :
    HasHodgeTateWeightMultiset H ρ' γ M := fun i => by rw [finrank_HT γ i X h]; exact ha i

theorem isRepL_conj {H : Subgroup (Γ p)} {ρ ρ' : LocalGaloisMatrixFunction p n} (X : GL (Fin n) (PadicAlgClosure p))
    (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) (ha : IsContinuousRepOnOpenSubgroup H ρ) : IsContinuousRepOnOpenSubgroup H ρ' := by
  obtain ⟨h0, h1, h2⟩ := ha
  refine ⟨h0, fun a ha b hb => ?_, ?_⟩
  · rw [h _ (H.mul_mem ha hb), h a ha, h b hb, h1 a ha b hb]; group
  · have : ContinuousOn (fun g => X.val * (ρ g).val * (X⁻¹).val) (H : Set (Γ p)) :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn h2
    refine this.congr fun g hg => ?_
    rw [h g hg]; rfl

theorem crys_conj {H : Subgroup (Γ p)} {ρ ρ' : LocalGaloisMatrixFunction p n} (X : GL (Fin n) (PadicAlgClosure p))
    (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) (ha : IsCrystallineRep H ρ) : IsCrystallineRep H ρ' :=
  ⟨isRepL_conj X h ha.1, adm_conj _ X h ha.2⟩

theorem deRham_conj {H : Subgroup (Γ p)} {ρ ρ' : LocalGaloisMatrixFunction p n} (X : GL (Fin n) (PadicAlgClosure p))
    (h : ∀ g ∈ H, ρ' g = X * ρ g * X⁻¹) (ha : IsDeRhamLocalRep H ρ) : IsDeRhamLocalRep H ρ' :=
  ⟨isRepL_conj X h ha.1, adm_conj _ X h ha.2⟩

end DworkFamily.SatakeParameterLemmas
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
def CyclotomicCompositumGaloisClosure (E F : Fld) (e : ℕ) : Fld := IntermediateField.normalClosure ℚ (E ⊔ F ⊔ cyc e : Fld) Qb
end DworkFamily
end
end
section

open scoped NumberField
open IsDedekindDomain

noncomputable section
namespace DworkFamily.T
def StableLatticeExists₅ : Prop := ∀ (l n : ℕ) [Fact l.Prime] (F : St.Fld), FiniteDimensional ℚ F → ∀ ρ : St.Rep l n, St.IsRep F ρ →
  ∃ (X : GL (Fin n) (St.Ql l)) (r : AutomorphyLiftingStatement.Rep n (AutomorphyLiftingStatement.Ol l)), ∀ g ∈ St.Gal F, AutomorphyLiftingStatement.gen r g = X * ρ g * X⁻¹
end DworkFamily.T
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Topology

noncomputable section
namespace DworkFamily.SatakeParameterLemmas

theorem const_near {M : Type*} [TopologicalSpace M] [T1Space M] {F : Fld} [FiniteDimensional ℚ F]
    (f : G → M) (m₀ : M) (S : Set G) (hc : ContinuousOn f (Gal F : Set G)) (h1 : f 1 = m₀)
    (hfin : (f '' S).Finite) : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ S, g ∈ Gal N → f g = m₀ := by
  have hopen : IsOpen (Gal F : Set G) := IntermediateField.fixingSubgroup_isOpen F
  have hn : (Gal F : Set G) ∈ 𝓝 (1 : G) := hopen.mem_nhds (one_mem (Gal F))
  have hca : ContinuousAt f 1 := hc.continuousAt hn
  have hU : ((f '' S) \ {m₀})ᶜ ∈ 𝓝 (f 1) := by
    rw [h1]
    exact (hfin.subset Set.sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨N, hN, hsub⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 (hca hU)
  refine ⟨N, hN, fun g hg hgN => ?_⟩
  by_contra hne
  exact hsub hgN ⟨⟨g, hg, rfl⟩, hne⟩

end DworkFamily.SatakeParameterLemmas
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open scoped Matrix

noncomputable section
namespace DworkFamily.SatakeParameterLemmas
variable {l n : ℕ} [Fact l.Prime] {F : Fld} {ρ : St.Rep l n} {R : Rep n (Ol l)} {X : GL (Fin n) (Ql l)}

theorem genMap_inj : Function.Injective
    (Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap (Ol l) (Ql l))) := fun a b h => by
  refine Units.ext (Matrix.ext fun i j => Subtype.val_injective ?_)
  exact congrArg (fun M : GL (Fin n) (Ql l) => M.val i j) h

theorem gen_eq_one {g : G} (h : gen R g = 1) : R g = 1 :=
  genMap_inj (h.trans (map_one _).symm)

theorem rho_one (hρ : St.IsRep F ρ) : ρ 1 = 1 := by
  have h1 : (1 : G) ∈ Gal F := one_mem _
  have := hρ.1 1 h1 1 h1
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm

theorem rho_inv (hρ : St.IsRep F ρ) {g : G} (hg : g ∈ Gal F) : ρ g⁻¹ = (ρ g)⁻¹ := by
  have := hρ.1 g⁻¹ (inv_mem hg) g hg
  rw [inv_mul_cancel, rho_one hρ] at this
  exact eq_inv_of_mul_eq_one_left this.symm

section
variable (hρ : St.IsRep F ρ) (hX : ∀ g ∈ Gal F, gen R g = X * ρ g * X⁻¹)
include hρ hX

theorem lift_hom : IsHom (Gal F) R := fun a ha b hb => by
  refine genMap_inj ?_
  rw [map_mul]
  change gen R (a * b) = gen R a * gen R b
  rw [hX _ (mul_mem ha hb), hX a ha, hX b hb, hρ.1 a ha b hb]
  group

theorem lift_rep : IsRep (Gal F) R := by
  refine ⟨lift_hom hρ hX, ?_⟩
  have : ContinuousOn (fun g => X.val * (ρ g).val * (X⁻¹).val) (Gal F : Set G) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).comp_continuousOn hρ.2
  refine this.congr fun g hg => ?_
  rw [hX g hg]; rfl
end

theorem charpoly_lift (hX : ∀ g ∈ Gal F, gen R g = X * ρ g * X⁻¹) {g : G} (hg : g ∈ Gal F) :
    (gen R g).val.charpoly = (ρ g).val.charpoly := by
  rw [hX g hg, Units.val_mul, Units.val_mul, Matrix.coe_units_inv]
  exact Matrix.charpoly_units_conj X (ρ g).val

theorem eps_ne (g : G) : eps l g ≠ 0 := by
  unfold eps
  simp

theorem unram_lift (hX : ∀ g ∈ Gal F, gen R g = X * ρ g * X⁻¹) {P : Ideal Zb}
    (h : ∀ g ∈ Ine P ⊓ Gal F, ρ g = 1) : Unram F P R := fun g hg => gen_eq_one (by
  rw [hX g hg.2, h g hg]; group)

theorem frobCharpoly_integral_lift (ι : Ql l ≃+* ℂ) (hX : ∀ g ∈ Gal F, gen R g = X * ρ g * X⁻¹) {P : Ideal Zb}
    {H : Polynomial ℂ} (h : ∀ g ∈ Ine P ⊓ Gal F, ρ g = 1)
    (h' : ∀ φ, St.IsFrob F P φ → ((ρ φ⁻¹).val.charpoly.map ι.toRingHom) = H) : PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι F P R H :=
  ⟨unram_lift hX h, fun φ hφ => by rw [charpoly_lift hX (inv_mem hφ.1)]; exact h' φ hφ⟩

theorem fin_lift [FiniteDimensional ℚ F] (hρ : St.IsRep F ρ) (hX : ∀ g ∈ Gal F, gen R g = X * ρ g * X⁻¹)
    {P : Ideal Zb} (h : (ρ '' (Ine P ⊓ Gal F : Subgroup G)).Finite) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal F ⊓ Gal N, R g = 1 := by
  obtain ⟨N, hN, hh⟩ := const_near (F := F) (fun g => (ρ g).val) 1 (Ine P ⊓ Gal F : Subgroup G) hρ.2
    (by rw [rho_one hρ]; rfl) (by
      have := h.image Units.val
      rwa [Set.image_image] at this)
  refine ⟨N, hN, fun g hg => gen_eq_one ?_⟩
  have h1 : ρ g = 1 := Units.ext (hh g hg.1 hg.2)
  rw [hX g hg.1.2, h1]
  group

end DworkFamily.SatakeParameterLemmas
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Matrix

noncomputable section
namespace DworkFamily.SatakeParameterLemmas
variable {l n : ℕ} [Fact l.Prime] {F : Fld} {ρ : St.Rep l n} {R : Rep n (Ol l)} {X : GL (Fin n) (Ql l)}

theorem q_eq {K : Fld} [NumberField K] {P : Ideal Zb} {v : HeightOneSpectrum (𝓞 K)}
    (h : v.asIdeal = P.under (𝓞 K)) : RamanujanSelberg.q v = (GaloisComparison.qq K P : ℝ) := by
  unfold RamanujanSelberg.q GaloisComparison.qq
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, h]

end DworkFamily.SatakeParameterLemmas
end
end
section

open Matrix CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace DworkFamily.StableLatticeBoundedMonoid
variable {l n : ℕ} [Fact l.Prime]

theorem pid (E : Cf l) (fd : FiniteDimensional ℚ_[l] E) : IsPrincipalIdealRing (OE E) := by
  obtain ⟨-, ⟨ϖ, h1, h2⟩, hn, -, hl, -, hm⟩ := LocalLiftingRing.oEx l E fd
  have nf : ¬ IsField (OE E) := fun h => by
    have e := IsLocalRing.isField_iff_maximalIdeal_eq.1 h
    have a : (l : OE E) ∈ IsLocalRing.maximalIdeal (OE E) := (hm _).2 LocalLiftingRing.norm_natCast_coefficientRing_lt_one
    rw [e, Ideal.mem_bot] at a
    exact LocalLiftingRing.l_ne (l := l) (by simpa using congrArg Subtype.val a)
  have mp : (IsLocalRing.maximalIdeal (OE E)).IsPrincipal := ⟨ϖ, le_antisymm
    (fun o ho => Ideal.mem_span_singleton.2 (h2 o ((hm o).1 ho)))
    ((Ideal.span_singleton_le_iff_mem _).2 ((hm _).2 h1))⟩
  have d : IsDiscreteValuationRing (OE E) := ((IsDiscreteValuationRing.TFAE (OE E) nf).out 1 5).2 mp
  exact d.toIsPrincipalIdealRing

theorem bdd {k : Fld} {ρ : Rep n (Ql l)} (h : ContinuousOn (fun g => (ρ g).val) (Gal k)) :
    ∃ m : ℕ, ∀ g ∈ Gal k, ∀ i j, ‖(l : Ql l) ^ m * (ρ g).val i j‖ ≤ 1 := by
  have hK := (isClosed_Gal k).isCompact
  choose C hC using fun c : Fin n × Fin n => hK.exists_bound_of_continuousOn
    (f := fun g => (ρ g).val c.1 c.2) ((continuous_id.matrix_elem c.1 c.2).comp_continuousOn h)
  have hD : 0 < ∑ c, |C c| + 1 := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hD) (LocalLiftingRing.norm_l (l := l))
  refine ⟨m, fun g hg i j => ?_⟩
  have a : ‖(ρ g).val i j‖ ≤ ∑ c, |C c| + 1 :=
    ((hC (i, j) g hg).trans (le_abs_self _)).trans
      ((Finset.single_le_sum (f := fun c => |C c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))).trans
        (by linarith))
  rw [norm_mul, norm_pow]
  calc _ ≤ (∑ c, |C c| + 1)⁻¹ * (∑ c, |C c| + 1) := mul_le_mul hm.le a (norm_nonneg _) (by positivity)
    _ = 1 := inv_mul_cancel₀ hD.ne'
end DworkFamily.StableLatticeBoundedMonoid

namespace DworkFamily.T
open DworkFamily.StableLatticeBoundedMonoid

theorem lat : StableLatticeExists₅ := by
  intro l n _ F _ ρ hρ
  have hq : AutomorphicRepresentationsGL.IsRepQ (Gal F) ρ := hρ
  obtain ⟨E, fd, hE⟩ := AutomorphicRepresentationsGL.LB.def_fld hq
  obtain ⟨m, hm⟩ := bdd hq.2
  have := pid E fd
  let f : OE E →+* Ql l := (OE E).subtype
  let S : Set (Matrix (Fin n) (Fin n) (Ql l)) := (fun g => (ρ g).val) '' (Gal F : Set G)
  have h1 : ρ 1 = 1 := LocalLiftingRing.IsHom.one hq.1
  have c0 : ((l : OE E) ^ m) ≠ 0 := pow_ne_zero _ fun e => LocalLiftingRing.l_ne (l := l) (by simpa using congrArg Subtype.val e)
  obtain ⟨B, dB, hB⟩ := exists_lat f (S := S) c0 ⟨1, (Gal F).one_mem, by simp [h1]⟩
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨a * b, (Gal F).mul_mem ha hb, by simp [hq.1 a ha b hb]⟩)
    (by
      rintro _ ⟨g, hg, rfl⟩ i j
      have e : f ((l : OE E) ^ m) = (l : Ql l) ^ m := by simp [f]
      rw [e]
      exact ⟨⟨_, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨mul_mem (pow_mem (natCast_mem E l) m) (hE g hg i j), hm g hg i j⟩⟩, rfl⟩)
  have uB : IsUnit (B.map f) := (Matrix.isUnit_iff_isUnit_det _).2 (by
    have : (B.map f).det = f B.det := by
      rw [show B.map f = f.mapMatrix B from rfl, ← RingHom.map_det]
    rw [this]
    exact isUnit_iff_ne_zero.2 fun e => dB (Subtype.ext (by simpa [f] using e)))
  let Y : GL (Fin n) (Ql l) := uB.unit
  have hY : Y.val = B.map f := rfl
  have key : ∀ g ∈ Gal F, ∀ i j, (Y⁻¹ * ρ g * Y).val i j ∈ (algebraMap (Ol l) (Ql l)).range := fun g hg i j => by
    obtain ⟨A, hA⟩ := hB _ ⟨g, hg, rfl⟩
    have e : (Y⁻¹ * ρ g * Y).val = A.map f := by
      rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, hY, hA, ← hY, ← Matrix.mul_assoc, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Matrix.one_mul]
    rw [e]
    exact ⟨⟨_, mem_padicClosureIntegers_iff_norm_le_one₂.2 (LocalLiftingRing.nle (A i j))⟩, rfl⟩
  have ex : ∀ g, ∃ v : GL (Fin n) (Ol l), g ∈ Gal F →
      Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) v = Y⁻¹ * ρ g * Y := fun g => by
    by_cases hg : g ∈ Gal F
    · obtain ⟨v, hv⟩ := mem_range_GL (f := algebraMap (Ol l) (Ql l)) Subtype.val_injective (Y⁻¹ * ρ g * Y) (key g hg) (by
        have e : (Y⁻¹ * ρ g * Y)⁻¹ = Y⁻¹ * ρ g⁻¹ * Y := by rw [LocalLiftingRing.IsHom.inv hq.1 hg]; group
        rw [e]; exact key _ ((Gal F).inv_mem hg))
      exact ⟨v, fun _ => hv⟩
    · exact ⟨1, fun h => absurd h hg⟩
  choose r hr using ex
  refine ⟨Y⁻¹, r, fun g hg => ?_⟩
  simpa [gen] using hr g hg
end DworkFamily.T

end
end
