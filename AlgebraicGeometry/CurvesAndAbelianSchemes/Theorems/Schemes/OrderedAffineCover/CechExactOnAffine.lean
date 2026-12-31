import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.Away.Basic
import AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverOfOpen
import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.QuasicoherentExactness
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.CechExactDegreeZero
section
namespace FermatProofs.S_AlgebraicGeometry_Scheme_OrderedAffineCoverOf_ker_d_succ_le_range_d_of_isAffineOpen

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option autoImplicit false

p2m_open "AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_Scheme_OrderedAffineCoverOf_ker_d_succ_le_range_d_of_isAffineOpen.AlgebraicGeometry CategoryTheory TopologicalSpace Opposite"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.basicOpen_res Spec Scheme IsSeparated IsAffineOpen Scheme.OrderedAffineCoverOf Scheme.OrderedAffineCoverOf.Idx Scheme.OrderedAffineCoverOf.inter Scheme.OrderedAffineCoverOf.face Scheme.OrderedAffineCoverOf.moduleSections Scheme.OrderedAffineCoverOf.cochain Scheme.OrderedAffineCoverOf.res Scheme.OrderedAffineCoverOf.res_apply Scheme.OrderedAffineCoverOf.d Scheme.OrderedAffineCoverOf.d_apply Scheme.OrderedAffineCoverOf.aug Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated Scheme.OrderedAffineCover"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "basicOpen_res Γ basicOpen Opens basicOpen_le restrict OrderedAffineCoverOf OrderedAffineCoverOf.Idx OrderedAffineCoverOf.inter OrderedAffineCoverOf.face OrderedAffineCoverOf.moduleSections OrderedAffineCoverOf.cochain OrderedAffineCoverOf.res OrderedAffineCoverOf.res_apply OrderedAffineCoverOf.d OrderedAffineCoverOf.d_apply OrderedAffineCoverOf.aug OrderedAffineCover.isAffineOpen_inf_of_isSeparated OrderedAffineCover"
namespace OrderedAffineCoverOf
p2m_export "AlgebraicGeometry.Scheme.OrderedAffineCoverOf" "Idx inter face inter_le_inter_face inter_le_base moduleSections cochain res res_apply d d_apply aug isAffineOpen U le iSup_eq ι"
namespace Acyclic
p2m_open "AlgebraicGeometry.Scheme.OrderedAffineCoverOf AlgebraicGeometry.Scheme AlgebraicGeometry"

universe u

section RestrictionLemmas

variable {V : Scheme.{u}}

theorem res_refl {O : V.Opens} (h : O ≤ O) (x : Γ(V, O)) :
    (V.presheaf.map (homOfLE h).op).hom x = x := by
  have : (homOfLE h : O ⟶ O) = 𝟙 O := rfl
  rw [this, op_id, V.presheaf.map_id]; rfl

end RestrictionLemmas

section WholeSpace

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
variable {W : V.Opens} (K : Scheme.OrderedAffineCoverOf W) (i₀ : K.ι) (hi₀ : K.U i₀ = W)
include hi₀

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_ker_d_succ_le_range_d_of_isQuasicoherent.AlgebraicGeometry.OModulePresheaf.AffineAcyclicF (altImg altInsert altOpen_altInsert insPos)
def htpy (i : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    K.cochain (i + 1) →ₗ[R] K.cochain i :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections π
  LinearMap.pi fun σ =>
    if hσ : i₀ ∈ altImg K σ then 0
    else ((-1 : ℤ) ^ ((insPos K σ i₀ hσ : ℕ))) •
      ((Scheme.OrderedAffineCoverOf.res π
        (ge_of_eq (altOpen_altInsert K i₀ hi₀ σ hσ))).comp
        (LinearMap.proj (R := R) (altInsert K σ i₀ hσ)))

theorem htpy_apply (i : ℕ) (z : K.cochain (i + 1))
    (σ : K.Idx i) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    htpy π K i₀ hi₀ i z σ =
      if hσ : i₀ ∈ altImg K σ then 0
      else ((-1 : ℤ) ^ ((insPos K σ i₀ hσ : ℕ))) •
        (V.presheaf.map (homOfLE (ge_of_eq
          (altOpen_altInsert K i₀ hi₀ σ hσ))).op).hom
          (z (altInsert K σ i₀ hσ)) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  simp only [htpy, LinearMap.pi_apply]
  split_ifs with h
  · rfl
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Scheme.OrderedAffineCoverOf.res_apply]

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_ker_d_succ_le_range_d_of_isQuasicoherent.AlgebraicGeometry.OModulePresheaf.AffineAcyclicF (altFace_altInsert_insertPos altFace_altPos altIdx_val_altPos altImg_altFace altInsert_altFace_altPos altPos notMem_altImg_altFace resΓ_resΓ sign_rel)
open FermatProofs.S_AlgebraicGeometry_Scheme_OrderedAffineCoverOf_ker_d_zero_eq_range_aug.AlgebraicGeometry.Scheme.OrderedAffineCoverOf.Acyclic (altC_at_eq)
theorem htpy_rel (i : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    K.d π i ∘ₗ htpy π K i₀ hi₀ i
      + htpy π K i₀ hi₀ (i + 1) ∘ₗ K.d π (i + 1)
      = LinearMap.id := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  refine LinearMap.ext fun z => funext fun σ => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Pi.add_apply]
  by_cases hσ : i₀ ∈ altImg K σ
  ·
    rw [htpy_apply π K i₀ hi₀, dite_eq_left hσ, add_zero,
      Scheme.OrderedAffineCoverOf.d_apply]
    set p₀ := altPos K σ i₀ hσ with hp₀
    have hjp₀ : i₀ ∉ altImg K (K.face σ p₀) := by
      rw [altImg_altFace, hp₀, altIdx_val_altPos]
      exact Finset.notMem_erase _ _
    rw [Finset.sum_eq_single p₀]
    · rw [htpy_apply π K i₀ hi₀, dite_eq_right hjp₀,
        altFace_altPos K σ i₀ hσ hjp₀, map_zsmul, smul_smul,
        ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul,
        resΓ_resΓ,
        altC_at_eq z (altInsert_altFace_altPos K σ i₀ hσ hjp₀)
          _ le_rfl,
        res_refl]
    · intro j _ hj
      have hjmem : i₀ ∈ altImg K (K.face σ j) := by
        rw [altImg_altFace]
        refine Finset.mem_erase.mpr ⟨fun heq => hj ?_, hσ⟩
        have h1 : σ.1 j = σ.1 p₀ :=
          heq.symm.trans (altIdx_val_altPos K σ i₀ hσ).symm
        exact σ.2.injective h1
      rw [htpy_apply π K i₀ hi₀, dite_eq_left hjmem, map_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  ·
    rw [htpy_apply π K i₀ hi₀, dite_eq_right hσ,
      Scheme.OrderedAffineCoverOf.d_apply π K (i + 1) z,
      Fin.sum_univ_succAbove _ (insPos K σ i₀ hσ), map_add, smul_add,
      map_zsmul, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul,
      resΓ_resΓ,
      altC_at_eq z (altFace_altInsert_insertPos K σ i₀ hσ) _ le_rfl,
      res_refl, map_sum, Finset.smul_sum,
      Scheme.OrderedAffineCoverOf.d_apply π K i,
      add_comm (z σ), ← add_assoc, add_eq_right, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hjp := notMem_altImg_altFace K i₀ σ hσ p
    obtain ⟨heq, hparity⟩ := sign_rel K i₀ σ hσ p
    rw [htpy_apply π K i₀ hi₀, dite_eq_right hjp,
      map_zsmul, smul_smul, ← pow_add, resΓ_resΓ,
      map_zsmul, smul_smul, ← pow_add, resΓ_resΓ,
      altC_at_eq z heq _
        ((K.inter_le_inter_face σ p).trans
          (ge_of_eq (altOpen_altInsert K i₀ hi₀ _ hjp))),
      hparity, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

omit hi₀ in

def idx0 : K.Idx 0 :=
  ⟨fun _ => i₀, fun a b h => absurd (Subsingleton.elim (α := Fin 1) a b) (ne_of_lt h)⟩

theorem altOpen_idx0 :
    K.inter (idx0 K i₀) = W := by
  refine le_antisymm ((iInf_le _ 0).trans (le_of_eq hi₀)) (le_iInf fun j => ge_of_eq hi₀)

def hAug :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    K.cochain 0 →ₗ[R] Γ(V, W) :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections π
  (Scheme.OrderedAffineCoverOf.res π (altOpen_idx0 K i₀ hi₀).ge).comp
    (LinearMap.proj (idx0 K i₀))

theorem wholeSpace_exact (i : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    LinearMap.ker (K.d π (i + 1))
      ≤ LinearMap.range (K.d π i) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  intro z hz
  have key := htpy_rel π K i₀ hi₀ i
  have : z = K.d π i (htpy π K i₀ hi₀ i z) := by
    have := LinearMap.congr_fun key z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.mem_ker.mp hz, map_zero, add_zero] at this
    exact this.symm
  exact ⟨_, this.symm⟩

end WholeSpace

section AffineAcyclic

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
variable [IsSeparated π] {W : V.Opens} (K : Scheme.OrderedAffineCoverOf W)
include π

omit π in

@[reducible] noncomputable def moduleW_altC (i : ℕ) :
    Module Γ(V, W) (K.cochain i) :=
  @Pi.module _ _ _ _ _ (fun σ =>
    ((V.presheaf.map (homOfLE (K.inter_le_base σ)).op).hom).toModule)

omit π in
theorem smulW_apply {i : ℕ} (a : Γ(V, W)) (x : K.cochain i)
    (σ : K.Idx i) :
    letI := moduleW_altC K i
    (a • x) σ = (V.presheaf.map (homOfLE (K.inter_le_base σ)).op).hom a * x σ :=
  rfl

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_ker_d_succ_le_range_d_of_isQuasicoherent.AlgebraicGeometry.OModulePresheaf.AffineAcyclicF (resΓ_resΓ)
theorem alternatingDifferential_smul_section (i : ℕ) (a : Γ(V, W)) (x : K.cochain i) :
    letI := moduleW_altC K i
    letI := moduleW_altC K (i + 1)
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    K.d π i (a • x) = a • K.d π i x := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  funext τ
  rw [Scheme.OrderedAffineCoverOf.d_apply, smulW_apply, Scheme.OrderedAffineCoverOf.d_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smulW_apply, map_mul, resΓ_resΓ, mul_smul_comm]

noncomputable def rangeW (p : ℕ) :
    letI := moduleW_altC K (p + 1)
    Submodule Γ(V, W) (K.cochain (p + 1)) :=
  letI := moduleW_altC K (p + 1)
  letI := moduleW_altC K p
  letI := Scheme.OrderedAffineCoverOf.moduleSections π
  { carrier := Set.range (K.d π p)
    add_mem' := fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨w₁ + w₂, by rw [map_add, h₁, h₂]⟩
    zero_mem' := ⟨0, map_zero _⟩
    smul_mem' := fun a _ ⟨w, hw⟩ =>
      ⟨a • w, (alternatingDifferential_smul_section π K p a w).trans (congrArg (a • ·) hw)⟩ }

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_ker_d_succ_le_range_d_of_isQuasicoherent.AlgebraicGeometry.OModulePresheaf.AffineAcyclicF (altOpen_restrictBasic_le restrictBasic)
noncomputable def resBasic (hW : IsAffineOpen W) (f : Γ(V, W)) (q : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    K.cochain q
      →ₗ[R] Scheme.OrderedAffineCoverOf.cochain (restrictBasic π K hW f) q :=
  letI := Scheme.OrderedAffineCoverOf.moduleSections π
  LinearMap.pi fun σ =>
    (Scheme.OrderedAffineCoverOf.res π (altOpen_restrictBasic_le π K hW f σ)).comp
      (LinearMap.proj σ)

theorem resBasic_apply (hW : IsAffineOpen W) (f : Γ(V, W)) (q : ℕ)
    (x : K.cochain q)
    (σ : Scheme.OrderedAffineCoverOf.Idx (restrictBasic π K hW f) q) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    resBasic π K hW f q x σ
      = (V.presheaf.map (homOfLE
          (altOpen_restrictBasic_le π K hW f σ)).op).hom (x σ) := by
  simp only [resBasic, LinearMap.pi_apply, LinearMap.comp_apply,
    Scheme.OrderedAffineCoverOf.res_apply]
  rfl

theorem alternatingDifferential_resBasic (hW : IsAffineOpen W) (f : Γ(V, W)) (q : ℕ)
    (x : K.cochain q) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    Scheme.OrderedAffineCoverOf.d π (restrictBasic π K hW f) q
        (resBasic π K hW f q x)
      = resBasic π K hW f (q + 1) (K.d π q x) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  funext τ
  rw [Scheme.OrderedAffineCoverOf.d_apply, resBasic_apply, Scheme.OrderedAffineCoverOf.d_apply,
    map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [resBasic_apply, map_zsmul, resΓ_resΓ,
    resΓ_resΓ]
  rfl

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_ker_d_succ_le_range_d_of_isQuasicoherent.AlgebraicGeometry.OModulePresheaf.AffineAcyclicF (altOpen_restrictBasic isAffineOpen_altOpen)
theorem away_surj (hW : IsAffineOpen W) (f : Γ(V, W))
    {q : ℕ} (σ : Scheme.OrderedAffineCoverOf.Idx (restrictBasic π K hW f) q)
    (y : Γ(V, Scheme.OrderedAffineCoverOf.inter (restrictBasic π K hW f) σ)) :
    ∃ (n : ℕ) (a : Γ(V, K.inter σ)),
      (V.presheaf.map (homOfLE
          (altOpen_restrictBasic_le π K hW f σ)).op).hom a
        = (V.presheaf.map (homOfLE
            (((altOpen_restrictBasic π K hW f σ).le.trans inf_le_right).trans
              (V.basicOpen_le f))).op).hom f ^ n * y := by
  set g : Γ(V, K.inter σ) :=
    (V.presheaf.map (homOfLE (K.inter_le_base σ)).op).hom f
  have hDg : V.basicOpen g = Scheme.OrderedAffineCoverOf.inter (restrictBasic π K hW f) σ := by
    rw [Scheme.basicOpen_res, altOpen_restrictBasic]
  have := (isAffineOpen_altOpen π K σ).isLocalization_basicOpen g
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g ((V.presheaf.map (homOfLE hDg.le).op).hom y)
  refine ⟨n, a, ?_⟩
  have key := congrArg (V.presheaf.map (homOfLE hDg.ge).op).hom ha
  rw [map_mul, map_pow,
    show (algebraMap (V.presheaf.obj (Opposite.op (K.inter σ))) (V.presheaf.obj (Opposite.op (V.basicOpen g))) : _ →+* _)
        = (V.presheaf.map (homOfLE (V.basicOpen_le g)).op).hom from rfl,
    resΓ_resΓ, resΓ_resΓ, resΓ_resΓ,
    res_refl, resΓ_resΓ, mul_comm] at key
  exact key.symm

theorem away_ker (hW : IsAffineOpen W) (f : Γ(V, W))
    {q : ℕ} (σ : Scheme.OrderedAffineCoverOf.Idx (restrictBasic π K hW f) q)
    (x : Γ(V, K.inter σ))
    (hx : (V.presheaf.map (homOfLE
        (altOpen_restrictBasic_le π K hW f σ)).op).hom x = 0) :
    ∃ m : ℕ,
      (V.presheaf.map (homOfLE (K.inter_le_base σ)).op).hom f ^ m * x = 0 := by
  set g : Γ(V, K.inter σ) :=
    (V.presheaf.map (homOfLE (K.inter_le_base σ)).op).hom f
  have hDg : V.basicOpen g = Scheme.OrderedAffineCoverOf.inter (restrictBasic π K hW f) σ := by
    rw [Scheme.basicOpen_res, altOpen_restrictBasic]
  have := (isAffineOpen_altOpen π K σ).isLocalization_basicOpen g
  have hx' : (algebraMap (V.presheaf.obj (Opposite.op (K.inter σ))) (V.presheaf.obj (Opposite.op (V.basicOpen g)))) x = 0 := by
    rw [show (algebraMap _ _ : _ →+* _)
          = (V.presheaf.map (homOfLE (V.basicOpen_le g)).op).hom from rfl,
      ← resΓ_resΓ hDg.le (altOpen_restrictBasic_le π K hW f σ),
      hx, map_zero]
  obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers g) Γ(V, V.basicOpen g) x).mp hx'
  exact ⟨m, hm⟩

theorem smul_pow_mem_range (hW : IsAffineOpen W)
    (f : Γ(V, W)) (i₀ : K.ι) (hfi : V.basicOpen f ≤ K.U i₀)
    (p : ℕ) (z : K.cochain (p + 1))
    (hz : letI := Scheme.OrderedAffineCoverOf.moduleSections π
          K.d π (p + 1) z = 0) :
    letI := moduleW_altC K (p + 1)
    ∃ N : ℕ, f ^ N • z ∈ rangeW π K p := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  let := moduleW_altC K (p + 1)
  let := moduleW_altC K p
  set Kf := restrictBasic π K hW f with hKf

  have hi₀f : Kf.U i₀ = V.basicOpen f := inf_eq_right.mpr hfi
  have hzf : Scheme.OrderedAffineCoverOf.d π Kf (p + 1) (resBasic π K hW f (p + 1) z)
      = 0 := by
    rw [alternatingDifferential_resBasic, hz, map_zero]
  obtain ⟨w, hw⟩ := wholeSpace_exact π Kf i₀ hi₀f p
    (LinearMap.mem_ker.mpr hzf)

  choose nσ aσ haσ using fun σ => away_surj π K hW f σ (w σ)
  set N₁ : ℕ := Finset.univ.sup nσ with hN₁
  have hN₁le : ∀ σ, nσ σ ≤ N₁ := fun σ => Finset.le_sup (Finset.mem_univ σ)

  set a : K.cochain p := fun σ =>
    (V.presheaf.map (homOfLE (K.inter_le_base σ)).op).hom f ^ (N₁ - nσ σ) * aσ σ
    with ha_def

  have hresA : ∀ σ, resBasic π K hW f p a σ
      = (V.presheaf.map (homOfLE (((altOpen_restrictBasic π K hW f σ).le.trans
          inf_le_right).trans (V.basicOpen_le f))).op).hom f ^ N₁ * w σ := by
    intro σ
    rw [resBasic_apply, ha_def, map_mul, map_pow, resΓ_resΓ,
      haσ σ, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (hN₁le σ)]

  have hstep : resBasic π K hW f (p + 1) (K.d π p a)
      = resBasic π K hW f (p + 1) (f ^ N₁ • z) := by
    rw [← alternatingDifferential_resBasic]
    funext τ
    rw [Scheme.OrderedAffineCoverOf.d_apply, resBasic_apply, smulW_apply,
      map_pow, map_mul, map_pow, resΓ_resΓ]
    have hwτ := congrFun hw τ
    rw [Scheme.OrderedAffineCoverOf.d_apply, resBasic_apply] at hwτ
    rw [← hwτ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hresA, map_mul, map_pow, resΓ_resΓ, mul_smul_comm]

  have hker : ∀ τ : K.Idx (p + 1), ∃ m : ℕ,
      (V.presheaf.map (homOfLE (K.inter_le_base τ)).op).hom f ^ m
        * (K.d π p a τ - (f ^ N₁ • z) τ) = 0 := by
    intro τ
    refine away_ker π K hW f τ _ ?_
    have := congrFun hstep τ
    rw [resBasic_apply, resBasic_apply] at this
    rw [map_sub, this, sub_self]
  choose mτ hmτ using hker
  set N₂ : ℕ := Finset.univ.sup mτ
  refine ⟨N₁ + N₂, f ^ N₂ • a, ?_⟩
  rw [alternatingDifferential_smul_section]
  funext τ
  rw [smulW_apply, smulW_apply, map_pow, map_pow]
  have hN₂le : mτ τ ≤ N₂ := Finset.le_sup (f := mτ) (Finset.mem_univ τ)
  have key := hmτ τ
  rw [smulW_apply, map_pow] at key
  have key2 : (V.presheaf.map (homOfLE (K.inter_le_base τ)).op).hom f ^ N₂
      * (K.d π p a τ
        - (V.presheaf.map (homOfLE (K.inter_le_base τ)).op).hom f ^ N₁ * z τ)
      = 0 := by
    conv_lhs => rw [← Nat.sub_add_cancel hN₂le, pow_add, mul_assoc, key]
    exact mul_zero _
  rw [mul_sub, ← mul_assoc, ← pow_add, sub_eq_zero, add_comm N₂ N₁] at key2
  exact key2

open FermatProofs.S_AlgebraicGeometry_OModulePresheaf_ker_d_succ_le_range_d_of_isQuasicoherent.AlgebraicGeometry.OModulePresheaf.AffineAcyclicF (exists_refinement)
theorem _root_.AlgebraicGeometry.Scheme.OrderedAffineCoverOf.ker_d_succ_le_range_d_of_isAffineOpen (hW : IsAffineOpen W) (p : ℕ) :
    letI := Scheme.OrderedAffineCoverOf.moduleSections π
    LinearMap.ker (K.d π (p + 1))
      ≤ LinearMap.range (K.d π p) := by
  let := Scheme.OrderedAffineCoverOf.moduleSections π
  let := moduleW_altC K (p + 1)
  intro z hz
  obtain ⟨s, ιs, hspan, hle⟩ := exists_refinement K hW
  have : z ∈ rangeW π K p :=
    Submodule.mem_of_span_eq_top_of_smul_pow_mem _ s hspan z fun r =>
      smul_pow_mem_range π K hW r (ιs r) (hle r) p z hz
  exact this

end AffineAcyclic

end AlgebraicGeometry.Scheme.OrderedAffineCoverOf.Acyclic

end

universe u

end S_AlgebraicGeometry_Scheme_OrderedAffineCoverOf_ker_d_succ_le_range_d_of_isAffineOpen
end FermatProofs
end
