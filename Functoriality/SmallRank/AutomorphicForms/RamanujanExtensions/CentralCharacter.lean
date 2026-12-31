import Functoriality.SmallRank.Statements.CuspForms.Statement
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.BaseChangeFibres
import Functoriality.SmallRank.Statements.Ramanujan.SolubleAndSelfTwist
import Functoriality.SmallRank.Assembly.SolubleTransfers.ArtinAndTensorProducts
import Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Functoriality.SmallRank.LFunctions.Asai.TensorProductMain
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Functoriality.SmallRank.Assembly.CuspForms.Main
import Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.AbstractStatement
import Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.PowerSumInequality
import Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.PureCaseMultisets
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.PhragmenLindelof
import Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.TwoLevelExponent
import Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.CuspFormStatement
import Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.RankinSelberg
import Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.Ramanujan
import Functoriality.SmallRank.LFunctions.Asai.FamilyIntegral
import Functoriality.SmallRank.LFunctions.Asai.GlobalIdentity
import Functoriality.SmallRank.LFunctions.Asai.SphericalHeckeEigenfunctions
import Functoriality.SmallRank.LFunctions.ExteriorSquare.LittlewoodCombinatorics
import Functoriality.SmallRank.LFunctions.Asai.PoleTheorem
import Functoriality.SmallRank.LFunctions.Asai.OrderCaseAnalysis
import Functoriality.SmallRank.LFunctions.Asai.HeckeCharacterExtension
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SplitMultiplicityOne
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Functoriality.SmallRank.Assembly.CMFields.Main
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.LargePowerSum
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.Statement
import Functoriality.SmallRank.Statements.Ramanujan.OneTemperedPlace
import Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SingleMember
import Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystemExistence
import Functoriality.SmallRank.AutomorphicForms.FieldTransport.Clauses
import Functoriality.SmallRank.AutomorphicForms.FieldTransport.Completions
import Functoriality.SmallRank.Assembly.SolubleTransfers.BaseChangeInduction
import Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.InductionParameters
import Functoriality.SmallRank.Statements.BaseChange.QuadraticAutomorphicInduction
section
open NumberField IsDedekindDomain Matrix Complex Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace CyclicBaseChange.CentralCharacterForm
section gen
variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}
theorem scalarGL_val₂ (t : Aˣ) : (blockScalarDiagonal n t : GL (Fin n) A).val = (t : A) • (1 : Matrix (Fin n) (Fin n) A) := by
  ext a b
  by_cases h : a = b
  · subst h; simp [blockScalarDiagonal]
  · simp [blockScalarDiagonal, h]
theorem scalarDiagonal_one : (blockScalarDiagonal n (1 : Aˣ) : GL (Fin n) A) = 1 := Units.ext (by rw [scalarGL_val₂]; simp)
theorem scalarDiagonal_mul (s t : Aˣ) : (blockScalarDiagonal n (s * t) : GL (Fin n) A) = blockScalarDiagonal n s * blockScalarDiagonal n t :=
  Units.ext (by simp only [Units.val_mul, scalarGL_val₂]; simp [smul_smul, mul_comm])
theorem scalarGL_comm₃ (t : Aˣ) (g : GL (Fin n) A) : blockScalarDiagonal n t * g = g * blockScalarDiagonal n t :=
  Units.ext (by simp only [Units.val_mul, scalarGL_val₂]; simp)
theorem gl1 (g : GL (Fin 1) A) : g = blockScalarDiagonal 1 (GeneralLinearGroup.det g) := by
  refine Units.ext ?_
  ext a b
  obtain rfl : a = 0 := Subsingleton.elim _ _
  obtain rfl : b = 0 := Subsingleton.elim _ _
  simp [blockScalarDiagonal, GeneralLinearGroup.det]
def uu (ι : A →ₙ+* B) (x : Aˣ) : Bˣ := GeneralLinearGroup.det (emb (n := 1) ι (blockScalarDiagonal 1 x))
theorem val_unitsMap_nonUnital (ι : A →ₙ+* B) (x : Aˣ) : ((uu ι x : Bˣ) : B) = 1 + ι (x - 1) := by
  simp [uu, emb, blockScalarDiagonal, GeneralLinearGroup.det]
theorem emb_scalarGL₂ (ι : A →ₙ+* B) (x : Aˣ) : emb (n := n) ι (blockScalarDiagonal n x) = blockScalarDiagonal n (uu ι x) := by
  refine Units.ext ?_
  ext a b
  by_cases h : a = b
  · subst h; simp [emb, blockScalarDiagonal, val_unitsMap_nonUnital]
  · simp [emb, blockScalarDiagonal, h]
end gen
variable {F : Type} [Field F] [NumberField F]
theorem continuous_scalarDiagonal {B : Type} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] {n : ℕ} :
    Continuous (fun z : Bˣ => (blockScalarDiagonal n z : GL (Fin n) B)) := by
  have e : ∀ z : Bˣ, ((blockScalarDiagonal n z : GL (Fin n) B))⁻¹ = blockScalarDiagonal n z⁻¹ := fun z =>
    inv_eq_of_mul_eq_one_right (by rw [← scalarDiagonal_mul, mul_inv_cancel, scalarDiagonal_one])
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · refine continuous_matrix fun a b => ?_
    simp only [Function.comp, scalarGL_val₂, Matrix.smul_apply, smul_eq_mul]
    exact Units.continuous_val.mul continuous_const
  · simp only [e]
    refine continuous_matrix fun a b => ?_
    simp only [scalarGL_val₂, Matrix.smul_apply, smul_eq_mul]
    exact Units.continuous_coe_inv.mul continuous_const
theorem bound_one {x p C : ℝ} (hp : 0 < p) (h : ∀ k : ℕ, x ^ k * p ≤ C) (h0 : 0 ≤ x) : x ≤ 1 := by
  by_contra hx
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / p) (not_le.1 hx)
  have := h k
  rw [div_lt_iff₀ hp] at hk
  linarith
structure IsCentralCharacter₃ (f : Form F) (c : (Ad F)ˣ →* ℂ) : Prop where
  cont : Continuous c
  cen : ∀ z g, f.φ (blockScalarDiagonal f.n z * g) = c z * f.φ g
  nrm : ∀ z, ‖c z‖ = 1
theorem exists_cc (f : Form F) : ∃ c, IsCentralCharacter₃ f c := by
  obtain ⟨g₀, h₀⟩ : ∃ g, f.φ g ≠ 0 := Function.ne_iff.1 f.cusp.ne
  have key : ∀ z g, f.φ (blockScalarDiagonal f.n z * g) = f.φ (blockScalarDiagonal f.n z * g₀) / f.φ g₀ * f.φ g := fun z g => by
    obtain ⟨c, hc⟩ := f.cusp.cen z
    rw [hc, hc]; field_simp
  let c : (Ad F)ˣ →* ℂ :=
    { toFun := fun z => f.φ (blockScalarDiagonal f.n z * g₀) / f.φ g₀
      map_one' := by simp only [scalarDiagonal_one, one_mul]; exact div_self h₀
      map_mul' := fun x y => by
        simp only [scalarDiagonal_mul, mul_assoc]
        rw [key x (blockScalarDiagonal f.n y * g₀)]; field_simp }
  have cen : ∀ z g, f.φ (blockScalarDiagonal f.n z * g) = c z * f.φ g := key
  obtain ⟨C, hC⟩ := f.cusp.bdd
  have hp : 0 < ‖f.φ g₀‖ := norm_pos_iff.2 h₀
  have up : ∀ z, ‖c z‖ ≤ 1 := fun z => bound_one hp (C := C) (fun k => by
    have := hC (blockScalarDiagonal f.n (z ^ k) * g₀)
    rwa [cen, norm_mul, map_pow, norm_pow] at this) (norm_nonneg _)
  refine ⟨c, ?_, cen, fun z => le_antisymm (up z) ?_⟩
  · exact (f.cusp.cont.comp (continuous_scalarDiagonal.mul continuous_const)).div_const _
  · have h1 := up z⁻¹
    have h2 : c z⁻¹ * c z = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h3 : ‖c z⁻¹‖ * ‖c z‖ = 1 := by rw [← norm_mul, h2, norm_one]
    nlinarith [norm_nonneg (c z), norm_nonneg (c z⁻¹)]
section
variable {f : Form F} {c : (Ad F)ˣ →* ℂ}
def psi (c : (Ad F)ˣ →* ℂ) (g : G F 1) : ℂ := c (GeneralLinearGroup.det g)
theorem psi_mul (g h : G F 1) : psi c (g * h) = psi c g * psi c h := by simp [psi]
theorem psi_one : psi c 1 = 1 := by simp [psi]
end
end CyclicBaseChange.CentralCharacterForm
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter RamanujanSelberg
open NumberField.InfinitePlace.Completion
open scoped Classical ContDiff
noncomputable section
namespace CyclicBaseChange.CentralCharacterForm
variable {F : Type} [Field F] [NumberField F] {𝕜 : Type} [RCLike 𝕜]
theorem capelli_one {H : Type} [Group H] (j : GL (Fin 1) 𝕜 →* H) (φ : H → ℂ) (u : ℂ) (g : H) :
    capelli j u φ g = elementaryLieDerivative j 0 0 φ g + u * φ g := by
  simp [capelli, List.finRange_succ]
variable {f : Form F} {c : (Ad F)ˣ →* ℂ}
theorem lie_psi (j : GL (Fin 1) 𝕜 →* G F 1) (X : Matrix (Fin 1) (Fin 1) 𝕜) (g : G F 1) :
    lie j X (psi c) g = psi c g * lie j X (psi c) 1 := by
  simp only [lie, one_mul]
  rw [← deriv_const_mul_field]
  simp only [psi_mul]
theorem dE_psi_eq_mul (j : GL (Fin 1) 𝕜 →* G F 1) (g : G F 1) :
    elementaryLieDerivative j 0 0 (psi c) g = psi c g * elementaryLieDerivative j 0 0 (psi c) 1 := by
  simp only [elementaryLieDerivative]
  rw [lie_psi j _ g, lie_psi j (single 0 0 RCLike.I) g]
  ring
def uI (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) (x : 𝕜ˣ) : (Ad F)ˣ :=
  GeneralLinearGroup.det (infinitePlaceEmbedding (n := 1) w e (blockScalarDiagonal 1 x))
theorem infinitePlaceEmbedding_scalarGL {n : ℕ} (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) (x : 𝕜ˣ) :
    infinitePlaceEmbedding (n := n) w e (blockScalarDiagonal n x) = blockScalarDiagonal n (uI w e x) := emb_scalarGL₂ _ x
theorem smooth_psi (h : IsCentralCharacter₃ f c) {w : InfinitePlace F} {e : w.Completion ≃+* 𝕜} (hs : SmoothAt (infinitePlaceEmbedding w e) f.φ) :
    SmoothAt (infinitePlaceEmbedding w e) (psi c) := by
  intro g
  obtain ⟨g₀, h₀⟩ : ∃ g, f.φ g ≠ 0 := Function.ne_iff.1 f.cusp.ne
  obtain ⟨Φ, h1, h2⟩ := hs g₀
  let L : (Fin 1 → Fin 1 → 𝕜) → (Fin f.n → Fin f.n → 𝕜) := fun x a b => if a = b then x 0 0 else 0
  have hL : ContDiff ℝ ∞ L := contDiff_pi.2 fun a => contDiff_pi.2 fun b => by
    by_cases e : a = b
    · simp only [L, e, if_true]; exact contDiff_apply_apply ℝ 𝕜 0 0
    · simp only [L, e, if_false]; exact contDiff_const
  have hm : Set.MapsTo L {x | (Matrix.of x).det ≠ 0} {x | (Matrix.of x).det ≠ 0} := fun x hx => by
    have e : Matrix.of (L x) = diagonal fun _ => x 0 0 := by
      ext a b
      by_cases e : a = b
      · subst e; simp [L]
      · simp [L, e]
    show (Matrix.of (L x)).det ≠ 0
    rw [e, det_diagonal, Finset.prod_const]
    refine pow_ne_zero _ ?_
    have hx' : (Matrix.of x).det ≠ 0 := hx
    simpa [det_fin_one] using hx'
  refine ⟨fun x => psi c g * (Φ (L x) / f.φ g₀), contDiffOn_const.mul ((h1.comp hL.contDiffOn hm).div_const _), fun k => ?_⟩
  have e1 := h2 (blockScalarDiagonal f.n (GeneralLinearGroup.det k))
  rw [infinitePlaceEmbedding_scalarGL, ← scalarGL_comm₃, h.cen] at e1
  have e2 : (blockScalarDiagonal f.n (GeneralLinearGroup.det k)).val = L k.val := by
    rw [scalarGL_val₂]
    ext a b
    by_cases e : a = b
    · subst e; simp [L, GeneralLinearGroup.det]
    · simp [L, e]
  have e3 : Φ (blockScalarDiagonal f.n (GeneralLinearGroup.det k)).val = Φ (L k.val) := congrArg Φ e2
  show psi c (g * infinitePlaceEmbedding w e k) = psi c g * (Φ (L k.val) / f.φ g₀)
  rw [psi_mul, ← e3, ← e1, mul_div_cancel_right₀ _ h₀]
  conv_lhs => rw [gl1 k]
  rfl
theorem infAt_psi (h : IsCentralCharacter₃ f c) {w : InfinitePlace F} {e : w.Completion ≃+* 𝕜} {l} (hs : InfAt (infinitePlaceEmbedding w e) f.φ l) :
    InfAt (infinitePlaceEmbedding w e) (psi c) {elementaryLieDerivative (infinitePlaceEmbedding w e) 0 0 (psi c) 1} := by
  refine ⟨rfl, smooth_psi h hs.2.1, fun u g => ?_⟩
  rw [capelli_one, dE_psi_eq_mul]
  simp; ring
theorem infAt_eq {w : InfinitePlace F} {e : w.Completion ≃+* 𝕜} {d : ℂ} (hs : InfAt (infinitePlaceEmbedding w e) (psi c) {d}) :
    elementaryLieDerivative (infinitePlaceEmbedding w e) 0 0 (psi c) 1 = d := by
  have := hs.2.2 0 1
  rw [capelli_one, psi_one] at this
  simpa using this
end CyclicBaseChange.CentralCharacterForm
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter RamanujanSelberg
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical ContDiff ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.CentralCharacterForm
variable {F : Type} [Field F] [NumberField F]
abbrev eE {w : InfinitePlace F} (hw : IsComplex w) : w.Completion ≃+* ℂ := ringEquivComplexOfIsComplex hw
abbrev eB {w : InfinitePlace F} (hw : IsComplex w) : w.Completion ≃+* ℂ := (eE hw).trans (starRingAut : ℂ ≃+* ℂ)
theorem continuous_complexCompletionEquiv {w : InfinitePlace F} (hw : IsComplex w) : Continuous (eE hw) := (isometry_extensionEmbedding w).continuous
theorem continuous_eB {w : InfinitePlace F} (hw : IsComplex w) : Continuous (eB hw) :=
  continuous_conj.comp (continuous_complexCompletionEquiv hw)
theorem complexCompletionEquiv_algebraMap {w : InfinitePlace F} (hw : IsComplex w) (x : F) : eE hw (algebraMap F _ x) = w.embedding x :=
  extensionEmbedding_coe w (WithAbs.equiv w.1 |>.symm x) |>.trans (by simp)
theorem eB_algebraMap_eq_conjugate {w : InfinitePlace F} (hw : IsComplex w) (x : F) :
    eB hw (algebraMap F _ x) = ComplexEmbedding.conjugate w.embedding x := by
  show conj (eE hw (algebraMap F _ x)) = _
  rw [complexCompletionEquiv_algebraMap]; rfl
variable {f : Form F} {c : (Ad F)ˣ →* ℂ}
variable {𝕜 : Type} [RCLike 𝕜]
def eu (z : 𝕜) : 𝕜ˣ := (NormedSpace.isUnit_exp z).unit
theorem val_expUnit (z : 𝕜) : (eu z : 𝕜) = NormedSpace.exp z := rfl
theorem exp_unit (x : 𝕜) (t : ℝ) : (Matrix.isUnit_exp ((t : 𝕜) • (single 0 0 x : Matrix (Fin 1) (Fin 1) 𝕜))).unit =
    blockScalarDiagonal 1 (eu ((t : 𝕜) * x)) := by
  refine Units.ext ?_
  rw [scalarGL_val₂, IsUnit.unit_spec]
  have : (t : 𝕜) • (single 0 0 x : Matrix (Fin 1) (Fin 1) 𝕜) = diagonal (fun _ => (t : 𝕜) * x) := by
    ext a b
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    simp
  rw [this, Matrix.exp_diagonal]
  ext a b
  obtain rfl : a = 0 := Subsingleton.elim _ _
  obtain rfl : b = 0 := Subsingleton.elim _ _
  simp [Pi.exp_def, val_expUnit]
theorem lie_exp (j : GL (Fin 1) 𝕜 →* G F 1) (x : 𝕜) :
    lie j (single 0 0 x) (psi c) 1 = deriv (fun t : ℝ => psi c (j (blockScalarDiagonal 1 (eu ((t : 𝕜) * x))))) 0 := by
  simp only [lie, one_mul, exp_unit]
theorem diff_exp {j : GL (Fin 1) 𝕜 →* G F 1} (hs : SmoothAt j (psi c)) (x : 𝕜) :
    DifferentiableAt ℝ (fun t : ℝ => psi c (j (blockScalarDiagonal 1 (eu ((t : 𝕜) * x))))) 0 := by
  obtain ⟨Φ, h1, h2⟩ := hs 1
  let m : ℝ → (Fin 1 → Fin 1 → 𝕜) := fun t => (blockScalarDiagonal 1 (eu ((t : 𝕜) * x)) : GL (Fin 1) 𝕜).val
  have e : (fun t : ℝ => psi c (j (blockScalarDiagonal 1 (eu ((t : 𝕜) * x))))) = fun t => Φ (m t) := funext fun t => by
    rw [← h2, one_mul]
  have hm : DifferentiableAt ℝ m 0 := by
    refine differentiableAt_pi.2 fun a => differentiableAt_pi.2 fun b => ?_
    obtain rfl : a = 0 := Subsingleton.elim _ _
    obtain rfl : b = 0 := Subsingleton.elim _ _
    have : (fun t : ℝ => m t 0 0) = fun t : ℝ => NormedSpace.exp (t • x) := funext fun t => by
      simp [m, scalarGL_val₂, val_expUnit, RCLike.real_smul_eq_coe_mul]
    show DifferentiableAt ℝ (fun t : ℝ => m t 0 0) 0
    rw [this]
    exact (hasDerivAt_exp_smul_const (𝕂 := ℝ) x 0).differentiableAt
  have ho : IsOpen {x : Fin 1 → Fin 1 → 𝕜 | (Matrix.of x).det ≠ 0} :=
    isOpen_ne_fun (Continuous.matrix_det (continuous_id (X := Matrix (Fin 1) (Fin 1) 𝕜))) continuous_const
  have hm0 : m 0 ∈ {x : Fin 1 → Fin 1 → 𝕜 | (Matrix.of x).det ≠ 0} := by
    exact (Matrix.isUnits_det_units (blockScalarDiagonal 1 (eu (((0 : ℝ) : 𝕜) * x)) : GL (Fin 1) 𝕜)).ne_zero
  have hΦ : DifferentiableAt ℝ Φ (m 0) := (h1.contDiffAt (ho.mem_nhds hm0)).differentiableAt (by simp)
  rw [e]
  exact hΦ.comp (0 : ℝ) hm
theorem der_real {w : InfinitePlace F} (hw : IsReal w) {s : ℂ} (hs : InfAt (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) (psi c) {s}) :
    HasDerivAt (fun t : ℝ => c (uI w (ringEquivRealOfIsReal hw) (eu (((t : ℝ) : ℝ) * 1)))) s 0 := by
  have e := infAt_eq hs
  have d := (diff_exp hs.2.1 (1 : ℝ)).hasDerivAt
  rw [← lie_exp] at d
  have : elementaryLieDerivative (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) 0 0 (psi c) 1 = lie (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) (single 0 0 1) (psi c) 1 := by
    have z : lie (infinitePlaceEmbedding w (ringEquivRealOfIsReal hw)) (single 0 0 (RCLike.I : ℝ)) (psi c) 1 = 0 := by
      rw [lie_exp]
      simp
    simp only [elementaryLieDerivative]
    rw [z]
    simp
  rw [← e, this]
  exact d
theorem uI_eB_eq_uI_eE_conj {w : InfinitePlace F} (hw : IsComplex w) (y : ℂˣ) :
    uI w (eB hw) y = uI w (eE hw) (Units.map (starRingEnd ℂ : ℂ →* ℂ) y) := by
  refine Units.ext ?_
  show ((uu _ _ : (Ad F)ˣ) : Ad F) = ((uu _ _ : (Ad F)ˣ) : Ad F)
  rw [val_unitsMap_nonUnital, val_unitsMap_nonUnital]
  congr 1
  show (_, _) = (_, _)
  simp
  rfl
theorem expUnit_conj (z : ℂ) : Units.map (starRingEnd ℂ : ℂ →* ℂ) (eu z) = eu (conj z) := by
  refine Units.ext ?_
  simp only [Units.coe_map, val_expUnit, ← Complex.exp_eq_exp_ℂ]
  exact (Complex.exp_conj z).symm
theorem der_complex {w : InfinitePlace F} (hw : IsComplex w) {s s' : ℂ} (hs : InfAt (infinitePlaceEmbedding w (eE hw)) (psi c) {s})
    (hs' : InfAt (infinitePlaceEmbedding w (eB hw)) (psi c) {s'}) :
    HasDerivAt (fun t : ℝ => c (uI w (eE hw) (eu ((t : ℂ) * 1)))) (s + s') 0 := by
  have e := infAt_eq hs
  have e' := infAt_eq hs'
  have d := (diff_exp hs.2.1 (1 : ℂ)).hasDerivAt
  rw [← lie_exp] at d
  have P : ∀ (y : ℂˣ), psi c (infinitePlaceEmbedding w (eB hw) (blockScalarDiagonal 1 y)) = psi c (infinitePlaceEmbedding w (eE hw) (blockScalarDiagonal 1 (Units.map (starRingEnd ℂ : ℂ →* ℂ) y))) :=
    fun y => congrArg c (uI_eB_eq_uI_eE_conj hw y)
  have l1 : lie (infinitePlaceEmbedding w (eB hw)) (single 0 0 1) (psi c) 1 = lie (infinitePlaceEmbedding w (eE hw)) (single 0 0 1) (psi c) 1 := by
    rw [lie_exp, lie_exp]
    simp only [P, expUnit_conj]
    simp
  have l2 : lie (infinitePlaceEmbedding w (eB hw)) (single 0 0 RCLike.I) (psi c) 1 = - lie (infinitePlaceEmbedding w (eE hw)) (single 0 0 RCLike.I) (psi c) 1 := by
    rw [lie_exp, lie_exp]
    simp only [P, expUnit_conj]
    have := deriv_comp_neg (fun t : ℝ => psi c (infinitePlaceEmbedding w (eE hw) (blockScalarDiagonal 1 (eu ((RCLike.ofReal t : ℂ) * RCLike.I))))) 0
    simp only [neg_zero] at this
    have hc : ∀ t : ℝ, conj ((RCLike.ofReal t : ℂ) * RCLike.I) = (RCLike.ofReal (-t) : ℂ) * RCLike.I := fun t => by
      rw [map_mul, RCLike.conj_ofReal, RCLike.conj_I, RCLike.ofReal_neg]; ring
    simp only [hc]
    exact this
  have : s + s' = lie (infinitePlaceEmbedding w (eE hw)) (single 0 0 1) (psi c) 1 := by
    rw [← e, ← e']
    simp only [elementaryLieDerivative, l1, l2, Complex.finrank_real_complex]
    push_cast
    ring
  rw [this]
  exact d
end CyclicBaseChange.CentralCharacterForm
end
end
section
open NumberField IsDedekindDomain Matrix Complex Filter RamanujanSelberg
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical ContDiff ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.CentralCharacterForm
variable {F : Type} [Field F] [NumberField F] {f : Form F} {c : (Ad F)ˣ →* ℂ}
theorem inf_at_r {τ : F →+* ℂ} {w : InfinitePlace F} {n : ℕ} {φ : G F n → ℂ} {l} (h : HasInfinitesimalCharacter τ φ l) (hw : InfinitePlace.mk τ = w)
    (e : w.Completion ≃+* ℝ) : InfAt (infinitePlaceEmbedding w e) φ l := by
  subst hw; exact h.1 e
theorem inf_at_c {τ : F →+* ℂ} {w : InfinitePlace F} {n : ℕ} {φ : G F n → ℂ} {l} (h : HasInfinitesimalCharacter τ φ l) (hw : InfinitePlace.mk τ = w)
    (e : w.Completion ≃+* ℂ) (hc : Continuous e) (he : ∀ x : F, e (algebraMap F _ x) = τ x) : InfAt (infinitePlaceEmbedding w e) φ l := by
  subst hw; exact h.2 e hc he
section
variable {𝕜 : Type} [RCLike 𝕜]
theorem infiniteIdele_snd (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) (x : 𝕜ˣ) : (uI w e x).val.2 = 1 := by
  show ((uu _ x : (Ad F)ˣ) : Ad F).2 = 1
  rw [val_unitsMap_nonUnital]; exact add_zero _
theorem uI_apply_of_ne {w w' : InfinitePlace F} (h : w' ≠ w) (e : w.Completion ≃+* 𝕜) (x : 𝕜ˣ) : (uI w e x).val.1 w' = 1 := by
  show ((uu _ x : (Ad F)ˣ) : Ad F).1 w' = 1
  rw [val_unitsMap_nonUnital]
  show (1 : w'.Completion) + Pi.single (M := fun w : InfinitePlace F => w.Completion) w (e.symm (x - 1)) w' = 1
  rw [Pi.single_eq_of_ne h, add_zero]
theorem uI_apply_self (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) (x : 𝕜ˣ) : (uI w e x).val.1 w = e.symm x := by
  show ((uu _ x : (Ad F)ˣ) : Ad F).1 w = _
  rw [val_unitsMap_nonUnital]
  show (1 : w.Completion) + Pi.single (M := fun w : InfinitePlace F => w.Completion) w (e.symm (x - 1)) w = _
  rw [Pi.single_eq_same, map_sub, map_one]; ring
theorem uI_map_one (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) : uI w e 1 = 1 := by
  simp [uI, scalarDiagonal_one]
theorem expUnit_zero₂ : eu (0 : 𝕜) = 1 := Units.ext (by simp [val_expUnit])
end
structure PlaceZ (w : InfinitePlace F) (c : (Ad F)ˣ →* ℂ) (D : ℂ) (Z : ℝ → (Ad F)ˣ) : Prop where
  snd : ∀ t, (Z t).val.2 = 1
  ne : ∀ t w', w' ≠ w → (Z t).val.1 w' = 1
  self : ∀ t, extensionEmbedding w ((Z t).val.1 w) = (Real.exp t : ℝ)
  zero : Z 0 = 1
  der : HasDerivAt (fun t => c (Z t)) D 0
theorem place {s : (F →+* ℂ) → ℂ} (hs : ∀ τ, HasInfinitesimalCharacter τ (psi c) {s τ}) (w : InfinitePlace F) :
    ∃ Z, PlaceZ w c (∑ τ with InfinitePlace.mk τ = w, s τ) Z := by
  rcases isReal_or_isComplex w with hw | hw
  · have e : ({τ | InfinitePlace.mk τ = w} : Finset (F →+* ℂ)) = {w.embedding} := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        have h' : InfinitePlace.mk τ = InfinitePlace.mk w.embedding := by rw [h, mk_embedding]
        rcases mk_eq_iff.1 h' with h2 | h2
        · exact h2
        · have hr := ComplexEmbedding.isReal_iff.1 (isReal_iff.1 hw)
          rw [← star_star τ]
          show ComplexEmbedding.conjugate (ComplexEmbedding.conjugate τ) = _
          rw [h2, hr]
      · rintro rfl; exact mk_embedding w
    rw [e, Finset.sum_singleton]
    refine ⟨fun t => uI w (ringEquivRealOfIsReal hw) (eu (((t : ℝ) : ℝ) * 1)), ⟨fun t => infiniteIdele_snd _ _ _, fun t w' h => uI_apply_of_ne h _ _, fun t => ?_, ?_,
      der_real hw (inf_at_r (hs _) (mk_embedding w) _)⟩⟩
    · rw [uI_apply_self, ← extensionEmbeddingOfIsReal_apply hw]
      show (((ringEquivRealOfIsReal hw) ((ringEquivRealOfIsReal hw).symm _) : ℝ) : ℂ) = _
      rw [RingEquiv.apply_symm_apply, val_expUnit, mul_one, ← Real.exp_eq_exp_ℝ]
    · simp [expUnit_zero₂, uI_map_one]
  · have e : ({τ | InfinitePlace.mk τ = w} : Finset (F →+* ℂ)) = {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        have h' : InfinitePlace.mk w.embedding = InfinitePlace.mk τ := by rw [h, mk_embedding]
        exact mk_eq_iff.1 h' |>.imp Eq.symm Eq.symm
      · rintro (rfl | rfl)
        · exact mk_embedding w
        · rw [mk_conjugate_eq, mk_embedding]
    have ne : w.embedding ≠ ComplexEmbedding.conjugate w.embedding := fun h =>
      (isComplex_iff.1 hw) (ComplexEmbedding.isReal_iff.2 h.symm)
    rw [e, Finset.sum_pair ne]
    refine ⟨fun t => uI w (eE hw) (eu ((t : ℂ) * 1)), ⟨fun t => infiniteIdele_snd _ _ _, fun t w' h => uI_apply_of_ne h _ _, fun t => ?_, ?_,
      der_complex hw (inf_at_c (hs _) (mk_embedding w) _ (continuous_complexCompletionEquiv hw) (complexCompletionEquiv_algebraMap hw))
        (inf_at_c (hs _) (by rw [mk_conjugate_eq, mk_embedding]) _ (continuous_eB hw) (eB_algebraMap_eq_conjugate hw))⟩⟩
    · rw [uI_apply_self]
      show (eE hw) ((eE hw).symm _) = _
      rw [RingEquiv.apply_symm_apply, val_expUnit, mul_one, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
    · simp [expUnit_zero₂, uI_map_one]
theorem prod_fst {ι : Type} (S : Finset ι) (Z : ι → (Ad F)ˣ) (w : InfinitePlace F) :
    (∏ i ∈ S, Z i).val.1 w = ∏ i ∈ S, (Z i).val.1 w := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih]; rfl
theorem prod_snd {ι : Type} (S : Finset ι) (Z : ι → (Ad F)ˣ) (h : ∀ i, (Z i).val.2 = 1) :
    (∏ i ∈ S, Z i).val.2 = 1 := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    show (Z a).val.2 * (∏ i ∈ S, Z i).val.2 = 1
    rw [ih, h, one_mul]
end CyclicBaseChange.CentralCharacterForm
end
end
section
open NumberField Filter
namespace CyclicBaseChange
open SelfTwistTempered
theorem ramTwist (h : ∀ (K : CharactersWithLocalConditions.Fld) [NumberField K], SolubleTowers.Adm K → ∀ π : AutomorphicRepresentationsGL.UC K, π.1.1 ≤ 6 → TotallyRealAndCMFunctoriality.Tempered π) : RamTwist := by
  intro F K L _ _ _ _ _ _ _ _ _ _ _ _ hs f hn ⟨η, hη, nt, tw⟩
  obtain ⟨π, hπn, hsπ, -, -, ht⟩ := RamanujanSelberg.dnF K f
  obtain ⟨ω, hωn, hsω, -, -, -⟩ := RamanujanSelberg.dnF K η
  obtain ⟨f₀, k, l, _, _, _, ⟨σ⟩, a, b, st⟩ := RamanujanSelberg.mod.2 F K L hs
  obtain ⟨pl, hq, hd, hu⟩ := RamanujanSelberg.ClauseTransportFieldIso.setup RamanujanSelberg.tr σ
  obtain ⟨x, r⟩ := hd π
  obtain ⟨y, r'⟩ := hd ω
  have bT : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (π : AutomorphicRepresentationsGL.UC k), TotallyRealAndCMFunctoriality.Tempered π → RamanujanSelberg.TpR π := (RamanujanSelberg.b3 RamanujanSelberg.parU RamanujanSelberg.jacB).1
  have pk := A.plK'
  have ad : SolubleTowers.Adm k := ⟨f₀, l, inferInstance, inferInstance, a, b, st⟩
  have sa_x : ∀ v a, RamanujanSelberg.Sat v f.φ a → ArtinSatoTate.sa x (pl v) = a := fun v a s => by
    obtain ⟨s1, s2⟩ := hsπ v a s
    rw [((pk k).2.2 x).2 _ ((r.hsph v).2 s1) |>.1, r.hsat v s1, s2]
  have sa_y : ∀ v a, RamanujanSelberg.Sat v η.φ a → ArtinSatoTate.sa y (pl v) = a := fun v a s => by
    obtain ⟨s1, s2⟩ := hsω v a s
    rw [((pk k).2.2 y).2 _ ((r'.hsph v).2 s1) |>.1, r'.hsat v s1, s2]
  refine ht (RamanujanSelberg.ClauseTransportFieldIso.temperedCondition_of_rel r (bT k x (core SolubleTowers.M.I SolubleTowers.twF SolubleTowers.M.ac SolubleTowers.art A.dual_cusp_form_properties pk bT CyclicBaseChange.t4A h ad x y ?_ ?_ ?_ ?_)))
  · rw [r.hn, hπn]; exact hn
  · rw [r'.hn, hωn]; exact hη
  · filter_upwards [pl.symm.injective.tendsto_cofinite.eventually tw] with u ⟨a', c, s1, s2, e⟩
    have e1 := sa_x _ _ s1
    have e2 := sa_y _ _ s2
    simp only [Equiv.apply_symm_apply] at e1 e2
    exact ⟨c, e2, by rw [e1]; exact e⟩
  · intro H
    apply nt
    filter_upwards [pl.injective.tendsto_cofinite.eventually H, tw] with v e ⟨a', c, s1, s2, _⟩
    have e2 := sa_y _ _ s2
    rw [e] at e2
    rw [Multiset.singleton_inj.1 e2]
    exact s2
end CyclicBaseChange
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
namespace EvenRankFormsCMField
open RamanujanGL6.TemperedGLSixSeven
theorem asP2 : A.FlickerIntegralPole := A.asP (A.globP A.dominatedFamilyContinuation_holds) (A.dist A.hkE)
theorem asF2 (I : AutomorphicTensorProduct.In) : A.AsF := A.asF I asP2 (A.unramifiedHeckeExtension_of_extension (SolubleTowers.extC SolubleTowers.extA)) (A.splitStrongMultiplicityOne_of_split (SolubleTowers.splitC I))
theorem mA : RamanujanGL6.MeanA := RamanujanGL6.meanA RamanujanGL6.ordC (RamanujanGL6.ordI RamanujanGL6.ordC) RamanujanGL6.jM
theorem mB : RamanujanGL6.MeanB := RamanujanGL6.meanB RamanujanGL6.ordC (RamanujanGL6.ordI RamanujanGL6.ordC) RamanujanGL6.jM
theorem tR : RamanujanGL6.TopR := RamanujanGL6.topR RamanujanGL6.meanC mA RamanujanGL6.p7
theorem c6 : RamanujanGL6.AbstractTemperednessRankSix := RamanujanGL6.abstractTemperednessRankSix_of (RamanujanGL6.shape tR)
  (RamanujanGL6.noPure RamanujanGL6.meanC mA mB RamanujanGL6.div3 (RamanujanGL6.p4 RamanujanGL6.z4) (RamanujanGL6.p5 RamanujanGL6.z4) (RamanujanGL6.str6 RamanujanGL6.ordC RamanujanGL6.meanC mA tR))
theorem bcw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM := (LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh).bcW
theorem sys : RamanujanGL6.SysEx := RamanujanGL6.sysEx Top.inn TotallyRealFunctoriality.v4 (RamanujanGL6.rankinSelbergRegularity_holds Top.inn) (RamanujanGL6.asaiRegularity_of_weakBaseChange Top.inn AutomorphicTensorProduct.fl bcw (asF2 Top.inn)) Top.tGx
  Top.sh0 Top.sh Top.exE
theorem mono {k : Fld} [NumberField k] {σ : CF k} {a b : ℝ} (h : a ≤ b) (m : ExponentBoundAE {σ} a) : ExponentBoundAE {σ} b :=
  m.mono fun v g x hx => (g x hx).trans (Real.rpow_le_rpow_of_exponent_le (SymplecticTransfer.one_lt_residueCard₇ v).le h)
theorem top {k : Fld} [NumberField k] [IsCMField k] {σ : CF k} (u : σ.f.Unitary) (r : ℕ) (r3 : 3 ≤ r)
    (hk : σ.rk = 2 * (r + 1)) : ExponentBoundAE {σ} (1 / 2 - 1 / (2 * (r : ℝ))) := by
  obtain ⟨c, hc, -⟩ := Top.tGx k (Or.inr inferInstance)
  rcases newton_bound_or_lt_card_top_modulus Top.inn Top.delT Top.exE k c hc σ u r (by omega) with h | ⟨δ, d0, h⟩
  · exact h
  obtain ⟨A, i, a, -, hq, ra, ha, -⟩ := sys k σ σ u u
  obtain ⟨lt, b⟩ : δ < 1 / 4 ∧ RamanujanGL6.Bd A.q (A.sa a) δ := by
    refine pure_lt RamanujanGL6.ordC A d0 (ra.trans hk) ?_
    filter_upwards [i.injective.tendsto_cofinite.eventually h] with v g
    rw [ha, hq]
    exact g
  have rR : (3 : ℝ) ≤ r := by exact_mod_cast r3
  have e1 : 1 / (2 * (r : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine mono (a := δ) (by linarith) ?_
  have e' : ∀ᶠ w in cofinite, ∀ x ∈ A.sa a (i.symm w), ‖x‖ ≤ A.q (i.symm w) ^ δ :=
    i.symm.injective.tendsto_cofinite.eventually b
  filter_upwards [e'] with w g x m
  have := g x (by rw [ha, Equiv.apply_symm_apply]; exact m)
  rwa [hq, Equiv.apply_symm_apply] at this
theorem mem_bd {k : Fld} [NumberField k] [IsCMField k] {ρ : CF k} (u : ρ.f.Unitary) {n : ℕ} (h8 : 8 ≤ n) (he : Even n)
    (hr : ρ.rk ≤ n) : ExponentBoundAE {ρ} (1 / 2 - 1 / ((n : ℝ) - 2)) := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have e1 : (((r + 1 + (r + 1) : ℕ) : ℝ) - 2) = 2 * (r : ℝ) := by push_cast; ring
  rw [e1]
  have r3 : 3 ≤ r := by omega
  have rR : (3 : ℝ) ≤ r := by exact_mod_cast r3
  have p : 0 < ρ.rk := ρ.2
  by_cases h1 : ρ.rk = 1
  · refine mono ?_ (bd6 sys c6 u (by omega))
    have : 1 / (2 * (r : ℝ)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  by_cases h2 : ρ.rk = 2 * (r + 1)
  · exact top u r r3 h2
  obtain ⟨c, hc, -⟩ := Top.tGx k (Or.inr inferInstance)
  have b := ramanujanBoundAE_of_inputs Top.inn Top.delT Top.exE k c hc ρ u (by omega)
  refine mono ?_ b
  have a1 : 1 ≤ ρ.rk / 2 := by omega
  have a2 : ρ.rk / 2 ≤ r := by omega
  have a1' : (1 : ℝ) ≤ (ρ.rk / 2 : ℕ) := by exact_mod_cast a1
  have a2' : ((ρ.rk / 2 : ℕ) : ℝ) ≤ r := by exact_mod_cast a2
  have : 1 / (2 * (r : ℝ)) ≤ 1 / (2 * ((ρ.rk / 2 : ℕ) : ℝ)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  linarith
end EvenRankFormsCMField
open EvenRankFormsCMField in
theorem boundEven : BoundEven := by
  rintro F _ _ h f h8 he
  obtain ⟨k, _, σ, pl, tr, -, hq, m⟩ := model F h
  obtain ⟨π, M⟩ := m f
  have e : (ofUnitaryCusp π).rk = f.n := M.rk
  refine bd_of M Top.upgradeStatement_holds tr hq (Top.bdDn k tr (ofUnitaryCusp π) _ π.2.2 fun Q A' _ _ uA rA ρ mem => ?_)
  exact mem_bd (uA ρ mem) h8 he ((RamanujanGL6.TemperedGLSixSeven.rk_le mem).trans (rA.le.trans e.le))
end CyclicBaseChange
end
end
section
open NumberField
namespace CyclicBaseChange
theorem C.centralCharacter_aux_statement : C.TZc := fun k _ h => I.tz k
theorem C.arthurClozel_totallyComplex : C.ArthurClozel₂ C.TCx := C.acC (C.converseCyclicSteps_totallyComplex C.centralCharacter_aux_statement)
theorem baseChangeC : CyclicBaseChangeTotallyComplex := C.baseChangeC_of C.centralCharacter_aux_statement
end CyclicBaseChange
end
section
open NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.C.InductionArchimedeanParameters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers
open TotallyRealFunctoriality (IsExactInductionWithConstants)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem r1 [Algebra k K] [IsTotallyComplex K] (I : AutomorphicTensorProduct.In) (hW : WXa) (hP : PlaceDictionary₃) (h : k ≤ K) (hi : RamanujanSelberg.Inc k K)
    (AI : UnitaryConverseTheorem.SolubleBaseChangeInduction.AllAutomorphicInduction h) : RamanujanSelberg.R1 k K := by
  intro π
  have hB := SolubleTowers.E1.unit_one π
  obtain ⟨A, uA, wA, xA⟩ := AI (TotallyRealFunctoriality.ofUnitaryCusp π) (AutomorphicTensorProduct.unit_one.1 hB)
  obtain ⟨c, hG⟩ := TotallyRealFunctoriality.g1g I k K h (TotallyRealFunctoriality.ofUnitaryCusp π) A (AutomorphicTensorProduct.unit_one.1 hB) uA wA xA
  have iA := infChar_automorphicInduction SolubleTowers.M.hx ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds RankinSelbergTheory.Main.ms hG
  obtain ⟨p1, p2, p3, p4, p5⟩ := hP k K h hi
  obtain ⟨S, -, hS, hSat⟩ := p5 A
  obtain ⟨uS, iS⟩ := hS uA
  refine ⟨S, uS, fun v hv => ?_, fun τ => ?_⟩
  · have hU := (p3 v (fun w hw => (hv w hw).1)).1
    have hsB : ∀ w, und h w = v → SphI ({TotallyRealFunctoriality.ofUnitaryCusp π} : Isob K) w := fun w hw =>
      (SolubleTowers.E1.sph_one π w).2 (hv w (by rw [← (p1 w).1]; exact hw)).2
    obtain ⟨sA, eA⟩ := hW k K h _ A v hB uA wA hU hsB
    have e2 := (p4 (satI A v) (fun w => satI ({TotallyRealFunctoriality.ofUnitaryCusp π} : Isob K) w) v
      (fun c => CMBaseChange.satake_ne_zero₂ I sA 0 c rfl) (fun w hw c => CMBaseChange.satake_ne_zero₂ I (hsB w hw) 0 c rfl)).1 eA
    have h3 := hSat v sA
    rw [e2] at h3
    simpa only [SolubleTowers.E1.satake_singleton_ofUnitaryCusp₂] using h3
  · rw [iS, iA]
    simp only [SolubleTowers.E1.infinityType_singleton_ofUnitaryCusp, p2]
end CyclicBaseChange.C.InductionArchimedeanParameters
namespace CyclicBaseChange
open RamanujanSelberg SolubleTowers
theorem inductionQ : QuadraticInductionTotallyComplex := fun K K' _ _ _ _ _ _ h2 => by
  obtain ⟨k, k', _, _, _, s, σ, hle, hi, hc, -, -, -, hCy⟩ := SolubleTowers.modelsInAlgClosure_of_towers SolubleTowers.twF K K'
  have q : Algebra.IsQuadraticExtension K K' := { finrank_eq_two' := h2 }
  have hG : IsGalois K K' := inferInstance
  obtain ⟨t, τ, η, C⟩ := hCy hG (h2 ▸ Nat.prime_two)
  rw [h2] at C
  have tc : IsTotallyComplex k' := (CyclicBaseChange.C.SolubleTransferFields.totallyComplex_iff_isTotallyComplex k').1 fun φ r =>
    InfinitePlace.isComplex_mk_iff.1 (IsTotallyComplex.isComplex (InfinitePlace.mk (φ.comp σ.symm.toRingHom))) (r.comp _)
  have AI := CyclicBaseChange.C.allAutomorphicInduction_of_cyclic CyclicBaseChange.C.centralCharacter_aux_statement k k' 2 t τ η C Nat.prime_two (.inr ⟨rfl, tc⟩)
  have h1 := CyclicBaseChange.C.InductionArchimedeanParameters.r1 SolubleTowers.M.I (SolubleTowers.wXa SolubleTowers.M.I) (SolubleTowers.plD SolubleTowers.M.I) hle hi AI
  have T := SolubleTowers.M.automorphicTransferInputs_holds
  exact ((T.e2 T.dn T.up T.isobaricSumRealization₂ T.rkl T.rks K).2.2.2.2.2 K').1 ((T.t16 T.tr k k' K K' s σ hc).1 h1)
end CyclicBaseChange
end
end
