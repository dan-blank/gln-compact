import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.LaurentPolynomials
import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.CompactIntegration
import Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.UnramifiedComputation
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
theorem summable_iwasawa_torus_integral {f : Sp n (Fv F v) → ℂ} (h : iwasawaLOneNorm n v f < ⊤) : Summable fun μ : Fin n → ℤ =>
    (δinv n v μ : ℂ) * ∫ k : Kv n v, f (mS (tμ n v μ) * k.1) ∂normalizedHaar (Kv n v) Set.univ := by
  refine Summable.of_enorm (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun μ => ?_) h).ne
  rw [enorm_mul, ← ofReal_norm (δinv n v μ : ℂ), Complex.norm_real, Real.norm_of_nonneg (LC.δinv_pos μ).le]
  exact mul_le_mul_right (enorm_integral_le_lintegral_enorm _) _
theorem cont_K {f : Sp n (Fv F v) → ℂ} (h : Continuous f) (g) : Continuous fun k : Kv n v => f (g * k.1) :=
  h.comp (by fun_prop)
theorem iwasawaIntegral_add {f g : Sp n (Fv F v) → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : iwasawaLOneNorm n v f < ⊤) (h' : iwasawaLOneNorm n v g < ⊤) :
    iwasawaIntegral n v (fun x => f x + g x) = iwasawaIntegral n v f + iwasawaIntegral n v g := by
  unfold iwasawaIntegral
  rw [← (summable_iwasawa_torus_integral h).tsum_add (summable_iwasawa_torus_integral h')]
  refine tsum_congr fun μ => ?_
  rw [integral_add ((cont_K hf _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((cont_K hg _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), mul_add]
theorem iwasawaIntegral_mul (c : ℂ) (f : Sp n (Fv F v) → ℂ) : iwasawaIntegral n v (fun g => c * f g) = c * iwasawaIntegral n v f := by
  unfold iwasawaIntegral
  rw [← tsum_mul_left]
  exact tsum_congr fun μ => by rw [integral_const_mul]; ring
theorem nrm_add {f g : Sp n (Fv F v) → ℂ} (hf : Continuous f)
    (h : iwasawaLOneNorm n v f < ⊤) (h' : iwasawaLOneNorm n v g < ⊤) : iwasawaLOneNorm n v (fun x => f x + g x) < ⊤ := by
  refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.2 ⟨h, h'⟩)
  unfold iwasawaLOneNorm
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun μ => ?_
  rw [← mul_add, ← lintegral_add_left (cont_K hf _).enorm.measurable]
  exact mul_le_mul_right (lintegral_mono fun k => enorm_add_le _ _) _
theorem nrm_mul (c : ℂ) {f : Sp n (Fv F v) → ℂ} (h : iwasawaLOneNorm n v f < ⊤) :
    iwasawaLOneNorm n v (fun x => c * f x) < ⊤ := by
  refine lt_of_le_of_lt (le_of_eq ?_) (ENNReal.mul_lt_top (enorm_lt_top (x := c)) h)
  unfold iwasawaLOneNorm
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun μ => ?_
  simp only [enorm_mul]
  rw [lintegral_const_mul' _ _ enorm_ne_top, mul_left_comm]
variable {M : Mp n v ψ} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)}
theorem Zeta_smul (W Φ) (c : ℂ) (f : M.G → GL (Fin n) (Fv F v) → ℂ) :
    Zeta M W Φ (c • f) = c * Zeta M W Φ f := by
  rw [Zeta, Zeta, ← iwasawaIntegral_mul]
  congr 1; funext g; simp only [wPhi, Pi.smul_apply, smul_eq_mul]; ring
theorem isLocallyConstant_zeta_integrand (h : SectionIntegrandEquivariance M) (hW : IsWhittakerModel₂ ψ 𝒲) {W} (h1 : W ∈ 𝒲) (Φ) {f} (hf : IsSec M ⊤ 0 f) :
    IsLocallyConstant fun g => W g * wPhi M Φ f g :=
  (hW.1.2.2.1 W h1).isLocallyConstant.mul (h ⊤ 0 f Φ hf).2.1.isLocallyConstant
def ZetaConvergentSections (h : SectionIntegrandEquivariance M) (hW : IsWhittakerModel₂ ψ 𝒲) : Submodule ℂ (M.G → GL (Fin n) (Fv F v) → ℂ) where
  carrier := {f | IsSec M ⊤ 0 f ∧ (∀ x u a, UniT u → f x (u * a) = (ψ (supA u.val) : ℂ) * f x a) ∧
    ∀ W ∈ 𝒲, ∀ Φ, iwasawaLOneNorm n v (fun g => W g * wPhi M Φ f g) < ⊤}
  zero_mem' := ⟨IsSec.zero, by simp, fun W _ Φ => by simp [wPhi, iwasawaLOneNorm]⟩
  add_mem' := fun {f f'} a b => ⟨a.1.add b.1, fun x u c hu => by
      simp only [Pi.add_apply, a.2.1 x u c hu, b.2.1 x u c hu, mul_add], fun W h1 Φ => by
    convert nrm_add (isLocallyConstant_zeta_integrand h hW h1 Φ a.1).continuous (a.2.2 W h1 Φ) (b.2.2 W h1 Φ) using 3
    simp only [wPhi, Pi.add_apply]; ring⟩
  smul_mem' := fun c f a => ⟨a.1.smul c, fun x u b hu => by
      simp only [Pi.smul_apply, a.2.1 x u b hu, smul_eq_mul]; ring, fun W h1 Φ => by
    convert nrm_mul c (a.2.2 W h1 Φ) using 3
    simp only [wPhi, Pi.smul_apply, smul_eq_mul]; ring⟩
variable (h : SectionIntegrandEquivariance M) (hW : IsWhittakerModel₂ ψ 𝒲)
def ZetaTrilinearForm : 𝒲 →ₗ[ℂ] SchwartzBruhatSpace n v →ₗ[ℂ] ZetaConvergentSections h hW →ₗ[ℂ] ℂ where
  toFun W :=
    { toFun := fun Φ =>
        { toFun := fun f => Zeta M W.1 Φ f.1
          map_add' := fun f f' => by
            rw [Zeta, Zeta, Zeta, ← iwasawaIntegral_add (isLocallyConstant_zeta_integrand h hW W.2 Φ f.2.1).continuous
              (isLocallyConstant_zeta_integrand h hW W.2 Φ f'.2.1).continuous (f.2.2.2 _ W.2 Φ) (f'.2.2.2 _ W.2 Φ)]
            congr 1; funext g; simp only [wPhi, Submodule.coe_add, Pi.add_apply]; ring
          map_smul' := fun c f => Zeta_smul _ _ _ _ }
      map_add' := fun Φ Φ' => LinearMap.ext fun f => by
        change Zeta M _ _ _ = Zeta M _ _ _ + Zeta M _ _ _
        rw [Zeta, Zeta, Zeta, ← iwasawaIntegral_add (isLocallyConstant_zeta_integrand h hW W.2 Φ f.2.1).continuous
          (isLocallyConstant_zeta_integrand h hW W.2 Φ' f.2.1).continuous (f.2.2.2 _ W.2 Φ) (f.2.2.2 _ W.2 Φ')]
        congr 1; funext g; simp only [wPhi, map_add, Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := fun c Φ => LinearMap.ext fun f => by
        change Zeta M _ _ _ = c * Zeta M _ _ _
        rw [Zeta, Zeta, ← iwasawaIntegral_mul]
        congr 1; funext g; simp only [wPhi, map_smul, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring }
  map_add' W W' := LinearMap.ext fun Φ => LinearMap.ext fun f => by
    change Zeta M _ _ _ = Zeta M _ _ _ + Zeta M _ _ _
    rw [Zeta, Zeta, Zeta, ← iwasawaIntegral_add (isLocallyConstant_zeta_integrand h hW W.2 Φ f.2.1).continuous
      (isLocallyConstant_zeta_integrand h hW W'.2 Φ f.2.1).continuous (f.2.2.2 _ W.2 Φ) (f.2.2.2 _ W'.2 Φ)]
    congr 1; funext g; simp only [Submodule.coe_add, Pi.add_apply]; ring
  map_smul' c W := LinearMap.ext fun Φ => LinearMap.ext fun f => by
    change Zeta M _ _ _ = c * Zeta M _ _ _
    rw [Zeta, Zeta, ← iwasawaIntegral_mul]
    congr 1; funext g; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
theorem zetaTrilinearForm_apply (W Φ f) : ZetaTrilinearForm h hW W Φ f = Zeta M W.1 Φ f.1 := rfl
theorem Zeta_sum {κ : Type} [Fintype κ] {W} (h1 : W ∈ 𝒲) (Φ) (c : κ → ℂ) {f : κ → _}
    (hf : ∀ l, f l ∈ ZetaConvergentSections h hW) : Zeta M W Φ (∑ l, c l • f l) = ∑ l, c l * Zeta M W Φ (f l) := by
  have := map_sum (ZetaTrilinearForm h hW ⟨W, h1⟩ Φ) (fun l => c l • ⟨f l, hf l⟩) Finset.univ
  simp only [map_smul, zetaTrilinearForm_apply, smul_eq_mul, Submodule.coe_sum, Submodule.coe_smul] at this
  exact this
end SymplecticTransfer.LocalZetaIntegrals
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LocalZetaIntegrals
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {Λ : 𝔣.Lam} {θ : ℝ}
variable {du : Bool} {f f' : 𝔣.Z → M.G → 𝔣.Fn} {D D' : 𝔣.Z → ℂ} {G G' : 𝔣.Z → M.G → GL (Fin n) (Fv F v) → ℂ}
def WhittakerLinearCombination (Λ : 𝔣.Lam) {m : ℕ} (ρ : Fin m → 𝔣.Z → ℂ) (f' : Fin m → 𝔣.Z → M.G → 𝔣.Fn) (z : 𝔣.Z) (x : M.G)
    (a : GL (Fin n) (Fv F v)) : ℂ := ∑ l, ρ l z * Λ z (rt a (f' l z x))
theorem whittakerLinearCombination_eq_sum (du) {m : ℕ} (ρ : Fin m → 𝔣.Z → ℂ) (f' : Fin m → 𝔣.Z → M.G → 𝔣.Fn) (z : 𝔣.Z) :
    (fun x a => WhittakerLinearCombination Λ ρ f' z x (signedDualTwist du a)) = ∑ l, ρ l z • wh M 𝔣 Λ du z (f' l z) := by
  funext x a; simp [WhittakerLinearCombination, wh, Finset.sum_apply]
structure Ctx (M : Mp n v ψ) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) (Λ : 𝔣.Lam) (θ : ℝ) : Prop where
  h21 : SectionIntegrandEquivariance M
  fl : StFlat M 𝔣
  wm : IsWhittakerModel₂ ψ 𝒲
  jac : 𝔣.Jac ψ Λ
  lt : θ < 1 / 2
  rat : InRat M 𝔣
  za : ∀ du, ∀ W ∈ 𝒲, ∀ Φ f, FlatSec M 𝔣 du f →
    (∀ z, sgn 𝔣 du z ∈ LocalFactorsTheory.shiftedOrthantTubeDomain _ θ →
      iwasawaLOneNorm n v (fun g => W g * wPhi M Φ (wh M 𝔣 Λ du z (f z)) g) < ⊤) ∧
    ContinuousOn (fun z => VectorSectionZeta M 𝔣 Λ du W Φ f (sgn 𝔣 du z)) (LocalFactorsTheory.shiftedOrthantTubeDomain _ θ) ∧
    ∃ P Q : 𝔣.Z → ℂ, LocalFactorsTheory.Laurent (qv v) P ∧ LocalFactorsTheory.Laurent (qv v) Q ∧ ∀ z ∈ LocalFactorsTheory.shiftedOrthantTubeDomain _ θ,
      Q z ≠ 0 ∧ VectorSectionZeta M 𝔣 Λ du W Φ f (sgn 𝔣 du z) * Q z = P z
namespace Ctx
variable (C : Ctx M 𝒲 Λ θ)
include C
theorem rc0 (h : FlatSec M 𝔣 du f) {W} (hW : W ∈ 𝒲) (Φ) :
    RC (qv v) (shiftedOrthantTubeDomain _ θ) fun z => VectorSectionZeta M 𝔣 Λ du W Φ f (sgn 𝔣 du z) := by
  obtain ⟨-, c, P, Q, hP, hQ, e⟩ := C.za du W hW Φ f h
  obtain ⟨s, hs⟩ := tube_line θ (0 : 𝔣.Z)
  exact ⟨c, ratOn_of (one_lt_residueCard₇ v) hP hQ (fun h => (e _ hs).1 (congrFun h _)) fun z hz => (e z hz).2⟩
theorem rcP (h : FlatSec M 𝔣 false f) {W} (hW : W ∈ 𝒲) (Φ) :
    RC (qv v) (shiftedOrthantTubeDomain _ θ) (VectorSectionZeta M 𝔣 Λ false W Φ f) := C.rc0 h hW Φ
theorem rcM (h : FlatSec M 𝔣 true f) {W} (hW : W ∈ 𝒲) (Φ) :
    RC (qv v) (-shiftedOrthantTubeDomain _ θ) (VectorSectionZeta M 𝔣 Λ true W Φ f) := by
  simpa [sgn] using (C.rc0 h hW Φ).neg (one_lt_residueCard₇ v)
theorem rc (h : FlatSec M 𝔣 du f) {W} (hW : W ∈ 𝒲) (Φ) :
    RC (qv v) (strip _ (1 / 2 - θ)) (VectorSectionZeta M 𝔣 Λ du W Φ f) := by
  rw [strip_eq]
  cases du
  · exact (C.rcP h hW Φ).mono Set.inter_subset_left
  · exact (C.rcM h hW Φ).mono Set.inter_subset_right
end Ctx
end SymplecticTransfer.LocalZetaIntegrals
end
end
