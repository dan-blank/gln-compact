import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Defs
import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.BigImage
import Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
section
open scoped Matrix Pointwise Classical nonZeroDivisors
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld IsOpenKernelHom)
open EllipticTateModule.ResidualFullImage TotallyRealModularity.ResidualImagePowerSums TotallyRealModularity.G EllipticTateModule.BigImagePersistence
noncomputable section
namespace TotallyRealModularity.ResidualCompatibleSystem
variable {l : ℕ} [Fact l.Prime]

theorem zO_injective : Function.Injective (zO l) := fun a b e =>
  Subtype.ext ((algebraMap ℚ_[l] (Ql l)).injective (congrArg (fun x : Ol l => (x : Ql l)) e))

theorem generalLinearGroup_map_jz_injective : Function.Injective (Matrix.GeneralLinearGroup.map (n := Fin 2) (zO l)) := fun a b e =>
  Units.ext (Matrix.ext fun i j => zO_injective (by
    have : (Matrix.GeneralLinearGroup.map (n := Fin 2) (zO l) a).val i j =
      (Matrix.GeneralLinearGroup.map (n := Fin 2) (zO l) b).val i j := by rw [e]
    exact this))

theorem hom_of {H : Subgroup G} {ρ : Rep 2 ℤ_[l]} (h : IsRep H (repOverIntegralClosure ρ)) : IsHom H ρ := fun a ha b hb =>
  generalLinearGroup_map_jz_injective (by rw [map_mul]; exact h.1 a ha b hb)

theorem cont_of {H : Subgroup G} {ρ : Rep 2 ℤ_[l]} (h : IsRep H (repOverIntegralClosure ρ)) :
    ContinuousOn (fun g => (ρ g).val) H := by
  have iso : Isometry (fun x : ℤ_[l] => algebraMap ℚ_[l] (Ql l) (x : ℚ_[l])) := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_algebraMap']; rfl
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  refine iso.isEmbedding.isInducing.continuousOn_iff.2 ?_
  exact (continuous_id.matrix_elem i j).comp_continuousOn h.2

theorem red_zR_eq_map_jz (ρ : Rep 2 ℤ_[l]) (g : G) : red (repOverIntegralClosure ρ) g = Matrix.GeneralLinearGroup.map (zmodCastToCharField l) (md ρ g) :=
  Units.ext (Matrix.ext fun i j => f_eq _)

theorem isHom_md {H : Subgroup G} {ρ : Rep 2 ℤ_[l]} (h : IsHom H ρ) : IsHom H (md ρ) := fun a ha b hb => by
  show Matrix.GeneralLinearGroup.map _ _ = _
  rw [h a ha b hb]; exact map_mul _ _ _

theorem exists_finite_md_eq_one₂ {k : Fld} {ρ : Rep 2 ℤ_[l]} (h : IsHom (Gal k) ρ) (hc : ContinuousOn (fun g => (ρ g).val) (Gal k)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal k ⊓ Gal N, md ρ g = 1 := by
  have fz : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g : Gal k, (g : G) ∈ Gal N →
      g ∈ {g : Gal k | ∀ i j, ‖((ρ g).val - 1) i j‖ < 1} := by
    have c : Continuous fun g : Gal k => (ρ g).val := hc.domRestrict
    refine EllipticTateModule.ImaginaryQuadraticHeckeChar.small_N (IsOpen.mem_nhds ?_ fun i j => by simp [rho_one h])
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt ((c.sub continuous_const).matrix_elem i j).norm continuous_const
  obtain ⟨N, hN, fz⟩ := fz
  refine ⟨N, hN, fun g hg => Units.ext (Matrix.ext fun i j => ?_)⟩
  have h0 : PadicInt.toZMod (((ρ g).val - 1) i j) = 0 := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod]
    exact PadicInt.mem_nonunits.2 (fz ⟨g, hg.1⟩ hg.2 i j)
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h0
  rw [reductionMod_val, Matrix.map_apply, h0]
  by_cases e : i = j
  · subst e; simp
  · simp [e]

variable {u : ℕ} {k M : Fld} {a : Ideal Zb → M} {B : Finset ℕ} {lam : M →+* ℚ_[l]} {ρ : Rep 2 ℤ_[l]}

theorem det_inv (mb : CrystallineSystemMemberOddWeight u k M a B lam ρ) {g : G} (hg : g ∈ Gal k) :
    (ρ g⁻¹).val.det = (ez l g : ℤ_[l]) ^ u := by
  have h1 : ρ g⁻¹ * ρ g = 1 := by
    rw [← hom_of mb.rep _ (inv_mem hg) _ hg, inv_mul_cancel, rho_one (hom_of mb.rep)]
  have h2 : (ρ g⁻¹).val.det * (ρ g).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, h1]; simp
  have h3 := mb.det g hg
  calc (ρ g⁻¹).val.det = (ρ g⁻¹).val.det * ((ρ g).val.det * (ez l g : ℤ_[l]) ^ u) := by rw [h3, mul_one]
    _ = _ := by rw [← mul_assoc, h2, one_mul]

theorem det_frob (hk : FiniteDimensional ℚ k) (mb : CrystallineSystemMemberOddWeight u k M a B lam ρ) {P : Ideal Zb} {φ : G} (hP : P.IsMaximal)
    (lP : (l : Zb) ∉ P) (hφ : IsFrob k P φ) : (ρ φ⁻¹).val.det = ((normOfPlaceUnder k P ^ u : ℕ) : ℤ_[l]) := by
  rw [det_inv mb hφ.1, ez_eq_qP_of_isFrob hk hP lP hφ]; push_cast; rfl

theorem ps_tr {R : Type} [CommRing R] (h : Matrix (Fin 2) (Fin 2) R) :
    ∀ n, (h ^ n).trace = ps h.trace h.det n
  | 0 => by simp [ps]
  | 1 => by simp [ps]
  | n + 2 => by
    have ch : h ^ 2 = h.trace • h - h.det • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
    have e : h ^ (n + 2) = h.trace • h ^ (n + 1) - h.det • h ^ n := by
      rw [pow_add h n 2, ch, mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one, ← pow_succ]
    rw [e, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, ps_tr h (n + 1), ps_tr h n]
    rfl

end TotallyRealModularity.ResidualCompatibleSystem
end
end
