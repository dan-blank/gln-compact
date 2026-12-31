import AnabelianGeometry.ReciprocityLaw.DeRham.Basic
import AnabelianGeometry.ProPReciprocityLaw.Comparison.PeriodSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison
open AnabelianReciprocityLaw.DeRham UniformSpace

variable {p : ℕ} [Fact p.Prime] {K L : IntermediateField ℚ_[p] ℂ_[p]} {σ τ : ℂ_[p] ≃+* ℂ_[p]}

namespace Galois

section isometric
variable (hσ : ∀ x, ‖σ x‖ = ‖x‖)
include hσ

theorem continuous : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ hσ).continuous

theorem map_algebraMap (c : ℚ_[p]) : σ (algebraMap _ _ c) = algebraMap _ _ c :=
  (Padic.denseRange_ratCast p).induction_on c
    (isClosed_eq ((continuous hσ).comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _))
    fun _ => by simp

def toAlgEquiv : ℂ_[p] ≃ₐ[ℚ_[p]] ℂ_[p] := .ofRingEquiv (map_algebraMap hσ)

theorem map_mem [Normal ℚ_[p] K] {x : ℂ_[p]} (hx : x ∈ K) : σ x ∈ K := by
  have : _ = σ x := (toAlgEquiv hσ).restrictNormal_commutes K ⟨x, hx⟩
  exact this ▸ Subtype.prop _

end isometric

def extend : LocalGroup p →* (ℂ_[p] ≃+* ℂ_[p]) where
  toFun g := { act g with
    invFun := act g⁻¹
    left_inv z := by simp [← act_mul]
    right_inv z := by simp [← act_mul] }
  map_one' := RingEquiv.ext act_one
  map_mul' g h := RingEquiv.ext (act_mul g h)

@[simp] theorem extend_apply (g : LocalGroup p) (z : ℂ_[p]) : extend g z = act g z := rfl

theorem cyclotomicCharacter_extend (g : LocalGroup p) :
    ((cyclotomicCharacter ℂ_[p] p (extend g) : ℤ_[p]) : ℚ_[p]) = cyclotomic g := by
  refine congrArg _ (PadicInt.ext_of_toZModPow.1 fun n => ZMod.val_injective _ ?_)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ n)
  have hζ' := hζ.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective
  refine hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [← cyclotomicCharacter.spec p _ _ hζ'.pow_eq_one, ← map_pow,
    ← cyclotomicCharacter.spec p _ _ hζ.pow_eq_one]
  exact act_coe g ζ

def inclusion : PadicAlgCl p →ₐ[ℚ_[p]] ℂ_[p] := IsScalarTower.toAlgHom _ _ _

@[simp] theorem inclusion_apply (x : PadicAlgCl p) : inclusion x = x := rfl

theorem exists_coe_eq {z : ℂ_[p]} (hz : IsIntegral ℚ_[p] z) : ∃ x : PadicAlgCl p, x = z :=
  hz.mem_range_algebraMap_of_minpoly_splits (K := PadicAlgCl p) (IsAlgClosed.splits _)

variable (K) in
def group [FiniteDimensional ℚ_[p] K] : OpenSubgroup (LocalGroup p) where
  toSubgroup := (K.comap inclusion).fixingSubgroup
  isOpen' := by
    let f : K.comap inclusion →ₐ[ℚ_[p]] K :=
      (inclusion.comp (K.comap inclusion).val).codRestrict K.toSubalgebra fun x => x.2
    have := FiniteDimensional.of_injective f.toLinearMap f.injective
    exact IntermediateField.fixingSubgroup_isOpen _

theorem mem_group [FiniteDimensional ℚ_[p] K] {g : LocalGroup p} :
    g ∈ group K ↔ Fixes K (extend g) := by
  refine ⟨fun h => ⟨norm_act g, fun z hz => ?_⟩,
    fun h x => Completion.coe_injective _ ((act_coe g x).symm.trans (h.2 _ x.2))⟩
  obtain ⟨x, rfl⟩ := exists_coe_eq (z := z) ((IsIntegral.of_finite ℚ_[p] (⟨z, hz⟩ : K)).map K.val)
  exact (act_coe g x).trans (congrArg _ (h ⟨x, hz⟩))

theorem mem_of_invariant (h : AxSenTate p) [FiniteDimensional ℚ_[p] K] {z : ℂ_[p]}
    (hz : ∀ σ, Fixes K σ → σ z = z) : z ∈ K := by
  obtain ⟨x, rfl⟩ := h.invariants (group K) z fun g hg => hz _ (mem_group.1 hg)
  exact (InfiniteGalois.fixedField_fixingSubgroup (K.comap inclusion)).le fun g =>
    Completion.coe_injective _ ((act_coe g.1 x).symm.trans (hz _ (mem_group.1 g.2)))

theorem eq_zero_of_twisted (h : AxSenTate p) [FiniteDimensional ℚ_[p] K] {z : ℂ_[p]} {j : ℤ}
    (hj : j ≠ 0)
    (hz : ∀ σ, Fixes K σ → σ z = (ofInt K (cyclotomicCharacter ℂ_[p] p σ) : ℂ_[p]) ^ j * z) :
    z = 0 := by
  refine h.twisted (group K) (-j) z (neg_ne_zero.2 hj) fun g hg => ?_
  rw [zpow_neg, inv_smul_eq_iff₀ (zpow_ne_zero _ (cyclotomic_ne_zero g)), Algebra.smul_def, map_zpow₀,
    ← cyclotomicCharacter_extend]
  exact hz _ (mem_group.1 hg)

end Galois

theorem Fixes.one : Fixes K 1 := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem Fixes.fixesResidues (hσ : Fixes K σ) : FixesResidues K σ :=
  ⟨hσ.1, fun x hx => by simp [hσ.2 x hx.1]⟩

theorem FixesResidues.one : FixesResidues K 1 := Fixes.one.fixesResidues

theorem FixesResidues.mul (hσ : FixesResidues K σ) (hτ : FixesResidues K τ) :
    FixesResidues K (σ * τ) := by
  refine ⟨fun x => (hσ.1 _).trans (hτ.1 x), fun x hx => ?_⟩
  rw [RingAut.mul_apply, ← sub_add_sub_cancel _ (σ x), ← map_sub]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt ((hσ.1 _).trans_lt (hτ.2 x hx)) (hσ.2 x hx))

end MainClauses.AnabelianReciprocity.ProP.Comparison
