import Reciprocity.RegularWeight.RealGroups.UnitaryDomain.HolomorphicUniformisation
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.ModuliSpaces.BailyBorel.ReversedPolynomial
import Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.AdaptedCorrespondence
import Reciprocity.RegularWeight.Analysis.HermitianMatrices.SchwarzPick
import Functoriality.SmallRank.EtaleCohomology.CompactHausdorffSpaces.Defs
import Reciprocity.RegularWeight.RealGroups.UnitaryDomain.FrameCoordinates
import Functoriality.SmallRank.Analysis.SeveralComplexVariables.Osgood
import Reciprocity.RegularWeight.AutomorphicForms.UnitaryCusps.UniformisedVarieties
section
set_option linter.unusedSectionVars false
open MvPolynomial
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
namespace LineChartLocalisation

variable {e : ℕ} {B : Type} [CommRing B] [Algebra ℂ B] (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] B)
  (δ : MvPolynomial (Fin (e + 1)) ℂ) (k : Fin (e + 1))

def Psw : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] B := P.comp (rename (Equiv.swap 0 k))

theorem rename_swap_rename_swap₂ (p : MvPolynomial (Fin (e + 1)) ℂ) : rename (Equiv.swap 0 k) (rename (Equiv.swap 0 k) p) = p := by
  rw [rename_rename, show (⇑(Equiv.swap (0 : Fin (e + 1)) k) ∘ ⇑(Equiv.swap 0 k)) = id from
    funext fun x => Equiv.swap_apply_self _ _ _, rename_id_apply]

theorem finite_swapped_presentation (hf : P.toRingHom.Finite) : (Psw P k).toRingHom.Finite :=
  RingHom.Finite.comp (g := P.toRingHom) (f := (rename (Equiv.swap (0 : Fin (e + 1)) k)).toRingHom) hf
    (RingHom.Finite.of_surjective _ (renameEquiv ℂ (Equiv.swap (0 : Fin (e + 1)) k)).surjective)

theorem etale_awayMap_swapped_presentation (het : ∀ x, δ ∣ x → (Localization.awayMap P.toRingHom x).Etale) (x : MvPolynomial (Fin (e + 1)) ℂ)
    (hx : δ ∣ rename (Equiv.swap 0 k) x) : (Localization.awayMap (Psw P k).toRingHom x).Etale :=
  UniformisedCompactification.GenericEtaleMonic.away_comp P.toRingHom (rename (Equiv.swap (0 : Fin (e + 1)) k)).toRingHom
    (renameEquiv ℂ (Equiv.swap (0 : Fin (e + 1)) k)).bijective x (het _ hx)

abbrev FinitePointChart : Type := Localization.Away ((Psw P k).toRingHom (rename (Equiv.swap 0 k) δ))

def PTf : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] FinitePointChart P δ k := (IsScalarTower.toAlgHom ℂ B _).comp (Psw P k)

theorem fin_case (hf : P.toRingHom.Finite) (het : ∀ x, δ ∣ x → (Localization.awayMap P.toRingHom x).Etale) :
    ∃ (D : ℕ) (hη : IsUnit (PTf P δ k (rename (Equiv.swap 0 k) δ))),
      (IsLocalization.Away.lift (S := Localization.Away (rename (Equiv.swap 0 k) δ)) (rename (Equiv.swap 0 k) δ)
        (g := (PTf P δ k).toRingHom) hη).Finite ∧
      (IsLocalization.Away.lift (S := Localization.Away (rename (Equiv.swap 0 k) δ)) (rename (Equiv.swap 0 k) δ)
        (g := (PTf P δ k).toRingHom) hη).Etale ∧
      ∀ c : Fin (e + 1) → ℂ, {χ : FinitePointChart P δ k →ₐ[ℂ] ℂ | ∀ i, χ (PTf P δ k (X i)) = c i}.ncard ≤ D := by
  obtain ⟨D, hD⟩ := UniformisedCompactification.GenericEtaleMonic.fibre_bound (Fin (e + 1)) B (Psw P k) (finite_swapped_presentation P k hf)
  have hη : IsUnit (PTf P δ k (rename (Equiv.swap 0 k) δ)) :=
    IsLocalization.Away.algebraMap_isUnit ((Psw P k).toRingHom (rename (Equiv.swap 0 k) δ))
  have e1 : IsLocalization.Away.lift (S := Localization.Away (rename (Equiv.swap 0 k) δ)) (rename (Equiv.swap 0 k) δ)
      (g := (PTf P δ k).toRingHom) hη = Localization.awayMap (Psw P k).toRingHom (rename (Equiv.swap 0 k) δ) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (rename (Equiv.swap 0 k) δ))
    rw [IsLocalization.Away.lift_comp]
    refine RingHom.ext fun x => ?_
    simp only [Localization.awayMap, IsLocalization.Away.map, RingHom.comp_apply, IsLocalization.map_eq]
    rfl
  refine ⟨D, hη, ?_, ?_, fun c => ?_⟩
  · rw [e1]
    exact RingHom.localization_away_map_finite _ _ _ _ _ _ (finite_swapped_presentation P k hf)
  · rw [e1]
    exact etale_awayMap_swapped_presentation P δ k het _ (by rw [rename_swap_rename_swap₂])
  · exact fib_loc _ D _ (hD c).1 (hD c).2 _ fun χ hχ i => hχ i

end LineChartLocalisation
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open MvPolynomial
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification.LocalisationAtInfinity (polyAtInfinity)
namespace LineChartLocalisation

variable {e : ℕ} {B : Type} [CommRing B] [Algebra ℂ B] (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] B)
  (δ : MvPolynomial (Fin (e + 1)) ℂ) (k : Fin (e + 1))

def muI : MvPolynomial (Fin (e + 1)) ℂ := X 0 * rename (Equiv.swap 0 k) δ

theorem X_zero_dvd_muI : (X 0 : MvPolynomial (Fin (e + 1)) ℂ) ∣ muI δ k := dvd_mul_right _ _

theorem inf_case (hf : P.toRingHom.Finite) (het : ∀ x, δ ∣ x → (Localization.awayMap P.toRingHom x).Etale) :
    ∃ (D : ℕ) (hQ : IsUnit (ChartAtInfinity₂ (Psw P k) (X_zero_dvd_muI δ k) (polyAtInfinity (muI δ k)))),
      (IsLocalization.Away.lift (S := Localization.Away (polyAtInfinity (muI δ k))) (polyAtInfinity (muI δ k))
        (g := (ChartAtInfinity₂ (Psw P k) (X_zero_dvd_muI δ k)).toRingHom) hQ).Finite ∧
      (IsLocalization.Away.lift (S := Localization.Away (polyAtInfinity (muI δ k))) (polyAtInfinity (muI δ k))
        (g := (ChartAtInfinity₂ (Psw P k) (X_zero_dvd_muI δ k)).toRingHom) hQ).Etale ∧
      ∀ c : Fin (e + 1) → ℂ, {χ : Localization.Away ((Psw P k).toRingHom (muI δ k)) →ₐ[ℂ] ℂ |
        ∀ i, χ (ChartAtInfinity₂ (Psw P k) (X_zero_dvd_muI δ k) (X i)) = c i}.ncard ≤ D := by
  obtain ⟨D, hD⟩ := UniformisedCompactification.GenericEtaleMonic.fibre_bound (Fin (e + 1)) B (Psw P k) (finite_swapped_presentation P k hf)
  have hfin : (Localization.awayMap (Psw P k).toRingHom (muI δ k)).Finite :=
    RingHom.localization_away_map_finite _ _ _ _ _ _ (finite_swapped_presentation P k hf)
  have het' : (Localization.awayMap (Psw P k).toRingHom (muI δ k)).Etale := by
    refine etale_awayMap_swapped_presentation P δ k het _ ?_
    rw [muI, map_mul, rename_swap_rename_swap₂]
    exact dvd_mul_left _ _
  obtain ⟨hQ, h1, h2⟩ := exists_isUnit_chart_at_infinity (Psw P k) (X_zero_dvd_muI δ k) hfin het'
  refine ⟨D, hQ, h1, h2, fun c => ?_⟩
  refine fib_loc _ D _ (hD (Function.update c 0 (c 0)⁻¹)).1 (hD _).2 _ fun χ hχ i => ?_
  have hχ' : ∀ i, χ (ChartAtInfinity₂ (Psw P k) (X_zero_dvd_muI δ k) (X i)) = c i := hχ
  change χ (algebraMap B _ (Psw P k (X i))) = _
  by_cases hi : i = 0
  · subst hi
    have h0 := hχ' 0
    rw [ChartAtInfinity₂, aeval_X, Function.update_self] at h0
    rw [Function.update_self, ← h0]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul]
    have : algebraMap B (Localization.Away ((Psw P k).toRingHom (muI δ k))) (Psw P k (X 0)) =
        ((tU (Psw P k) (X_zero_dvd_muI δ k) : (Localization.Away ((Psw P k).toRingHom (muI δ k)))ˣ) :
          Localization.Away ((Psw P k).toRingHom (muI δ k))) := (coe_coordinate_unit_eq_algebraMap _ _).symm
    rw [this, Units.mul_inv, map_one]
  · have h0 := hχ' i
    rw [ChartAtInfinity₂, aeval_X, Function.update_of_ne hi] at h0
    rw [Function.update_of_ne hi, ← h0]
    rfl

end LineChartLocalisation
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry MvPolynomial
open NumberField
open UnitaryShimuraModels (Coc)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In jpA)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (pointCoordinates₂)
namespace LineChartLocalisation

theorem circ (ε : ℝ) (hε : 0 < ε) (v : ℂ) (hv : 0 < v.im) :
    (ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * v) ≠ 0 ∧
      ‖(ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * v)‖ < ε := by
  refine ⟨mul_ne_zero (by exact_mod_cast hε.ne') (Complex.exp_ne_zero _), ?_⟩
  have hre : (2 * (Real.pi : ℂ) * Complex.I * v).re = -(2 * Real.pi * v.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [norm_mul, Complex.norm_exp, hre, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have : Real.exp (-(2 * Real.pi * v.im)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  nlinarith

variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} [IsQuasiCompactSeparated Y] {f : Y ⟶ Sp ℂ}
  [SmoothOfRelativeDimension (unitaryDomainDim F) f] {ω : Coc X} {a : Y ⟶ X} [IsAffineHom a]

theorem loc_fin (hB : BranchLiftsWithMonodromy) (u : Unif F f ω a) {W : Y.Opens} (hW : IsAffineOpen W) [Algebra ℂ Γ(Y, W)]
    (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W) {e : ℕ} (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] Γ(Y, W))
    (hfin : P.toRingHom.Finite) (δ : MvPolynomial (Fin (e + 1)) ℂ)
    (het : ∀ x, δ ∣ x → (Localization.awayMap P.toRingHom x).Etale) (k : Fin (e + 1)) (c : Fin (e + 1) → ℂ)
    (s₀ : ℂ) (ε : ℝ) (hε : 0 < ε) (hne : ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → eval (Function.update c k (s₀ + s)) δ ≠ 0) :
    ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → InfiniteFrame F),
      (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
      ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → ∀ v : ℂ, 0 < v.im →
        pointCoordinates₂ P σ k = s₀ + ε * Complex.exp (2 * Real.pi * Complex.I * v) → ∃ β, u.π (j β) (Z β v) = (jpA hW hA σ).1 := by
  obtain ⟨D, hη, h1, h2, hcard⟩ := fin_case P δ k hfin het
  obtain ⟨y, hy, hyp⟩ := pt_map hW hA (FinitePointChart P δ k) (IsScalarTower.toAlgHom ℂ Γ(Y, W) (FinitePointChart P δ k))
  have hne' : ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → eval ((fun i => Function.update c k s₀ (Equiv.swap 0 k i)) +
      Pi.single 0 s) (rename (Equiv.swap 0 k) δ) ≠ 0 := by
    intro s hs hlt
    rw [eval_rename]
    have e1 : ((fun i => Function.update c k s₀ (Equiv.swap 0 k i)) + Pi.single 0 s : Fin (e + 1) → ℂ) ∘
        (Equiv.swap 0 k) = Function.update c k (s₀ + s) := funext fun l => by
      have := pt_swap k (Function.update c k s₀) s l
      rw [Function.update_self, Function.update_idem] at this
      exact this
    rw [e1]; exact hne s hs hlt
  obtain ⟨Bt, hBt, j, Z, γ, hZ, hpt⟩ := hB F X Y f ω a u e D (FinitePointChart P δ k) (PTf P δ k) (rename (Equiv.swap 0 k) δ)
    hη y hy h1 h2 hcard _ ε hε hne'
  refine ⟨Bt, hBt, j, Z, fun β => ⟨(hZ β).1, fun v hv => ((hZ β).2.2 v hv).1⟩, fun σ hσ v hv hk => ?_⟩
  obtain ⟨hs0, hslt⟩ := circ ε hε v hv
  have hcrd : pointCoordinates₂ P σ = Function.update c k (s₀ + ε * Complex.exp (2 * Real.pi * Complex.I * v)) :=
    funext fun l => by
      by_cases hl : l = k
      · subst hl; rw [Function.update_self]; exact hk
      · rw [Function.update_of_ne hl]; exact hσ l hl
  have hb : σ ((Psw P k).toRingHom (rename (Equiv.swap 0 k) δ)) ≠ 0 := by
    change σ (P (rename (Equiv.swap 0 k) (rename (Equiv.swap 0 k) δ))) ≠ 0
    rw [rename_swap_rename_swap₂, char_eval, hcrd]; exact hne _ hs0 hslt
  obtain ⟨χ, hχ⟩ := ext_loc _ σ hb
  obtain ⟨β, hβ⟩ := hpt χ v hv (fun i => by
    change χ (algebraMap _ _ (P (rename (Equiv.swap 0 k) (MvPolynomial.X i)))) = _
    have := pt_swap k (Function.update c k s₀) (ε * Complex.exp (2 * Real.pi * Complex.I * v)) (Equiv.swap 0 k i)
    rw [Equiv.swap_apply_self, Function.update_self, Function.update_idem] at this
    rw [this, rename_X, ← hcrd]
    exact AlgHom.congr_fun hχ _)
  exact ⟨β, by rw [hβ, hyp χ, hχ]⟩

end LineChartLocalisation
end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry MvPolynomial
open NumberField
open UnitaryShimuraModels (Coc)
open EtaleCohomologyTheory (SmallScheme₂ Sp specMapOfRingHom₂ IsQuasiCompactSeparated)
open UnitarySimilitudeShimura.AutomorphicAmpleness (ComplexPointsOver In jpA)
noncomputable section
namespace UnitaryCusps
variable [IwahoriModel.Rank]
open UniformisedCompactification (pointCoordinates₂)
open UniformisedCompactification.LocalisationAtInfinity (polyAtInfinity)
namespace LineChartLocalisation

variable {F : Type} [Field F] [NumberField F] [IsCMField F] {X Y : SmallScheme₂} [IsQuasiCompactSeparated Y] {f : Y ⟶ Sp ℂ}
  [SmoothOfRelativeDimension (unitaryDomainDim F) f] {ω : Coc X} {a : Y ⟶ X} [IsAffineHom a]

theorem loc_inf (hB : BranchLiftsWithMonodromy) (u : Unif F f ω a) {W : Y.Opens} (hW : IsAffineOpen W) [Algebra ℂ Γ(Y, W)]
    (hA : algebraMap ℂ Γ(Y, W) = UnitarySimilitudeShimura.AutomorphicAmpleness.rho f W) {e : ℕ} (P : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] Γ(Y, W))
    (hfin : P.toRingHom.Finite) (δ : MvPolynomial (Fin (e + 1)) ℂ)
    (het : ∀ x, δ ∣ x → (Localization.awayMap P.toRingHom x).Etale) (k : Fin (e + 1)) (c : Fin (e + 1) → ℂ)
    (ε : ℝ) (hε : 0 < ε) (hne : ∀ z : ℂ, 1 / ε < ‖z‖ → eval (Function.update c k z) δ ≠ 0) :
    ∃ (B : Type) (_ : Finite B) (j : B → u.J) (Z : B → ℂ → InfiniteFrame F),
      (∀ β, DifferentiableOn ℂ (Z β) {v | 0 < v.im} ∧ ∀ v : ℂ, 0 < v.im → IsNeg (Z β v)) ∧
      ∀ σ : Γ(Y, W) →ₐ[ℂ] ℂ, (∀ l, l ≠ k → pointCoordinates₂ P σ l = c l) → ∀ v : ℂ, 0 < v.im →
        pointCoordinates₂ P σ k * (ε * Complex.exp (2 * Real.pi * Complex.I * v)) = 1 →
        ∃ β, u.π (j β) (Z β v) = (jpA hW hA σ).1 := by
  obtain ⟨D, hQ, h1, h2, hcard⟩ := inf_case P δ k hfin het
  obtain ⟨y, hy, hyp⟩ := pt_map hW hA (Localization.Away ((Psw P k).toRingHom (muI δ k)))
    (IsScalarTower.toAlgHom ℂ Γ(Y, W) _)
  have hc0 : (fun i => Function.update c k 0 (Equiv.swap 0 k i)) 0 = 0 := by simp [Equiv.swap_apply_left]
  have hinv : ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → 1 / ε < ‖s⁻¹‖ := fun s hs hlt => by
    rw [norm_inv, ← one_div]; exact one_div_lt_one_div_of_lt (norm_pos_iff.2 hs) hlt
  have hne' : ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → eval ((fun i => Function.update c k 0 (Equiv.swap 0 k i)) +
      Pi.single 0 s) (polyAtInfinity (muI δ k)) ≠ 0 := by
    intro s hs hlt
    rw [UniformisedCompactification.PolynomialGrowthBound.eval_polyAtInfinity_add_single _ _ hc0 s hs]
    refine mul_ne_zero (pow_ne_zero _ hs) ?_
    have e0 : Function.update ((fun i => Function.update c k 0 (Equiv.swap 0 k i)) + Pi.single 0 s) 0 s⁻¹ =
        (fun i => Function.update c k 0 (Equiv.swap 0 k i)) + Pi.single 0 s⁻¹ := funext fun i => by
      by_cases hi : i = 0
      · subst hi; simp [Equiv.swap_apply_left]
      · simp [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
    rw [e0, muI, eval_mul, eval_X, eval_rename]
    refine mul_ne_zero ?_ ?_
    · simp [Equiv.swap_apply_left, hs]
    · have e1 : ((fun i => Function.update c k 0 (Equiv.swap 0 k i)) + Pi.single 0 s⁻¹ : Fin (e + 1) → ℂ) ∘
          (Equiv.swap 0 k) = Function.update c k s⁻¹ := funext fun l => by
        have := pt_swap k (Function.update c k 0) s⁻¹ l
        rw [Function.update_self, Function.update_idem, zero_add] at this
        exact this
      rw [e1]; exact hne _ (hinv s hs hlt)
  obtain ⟨Bt, hBt, j, Z, γ, hZ, hpt⟩ := hB F X Y f ω a u e D _ (ChartAtInfinity₂ (Psw P k) (X_zero_dvd_muI δ k)) (polyAtInfinity (muI δ k))
    hQ y hy h1 h2 hcard _ ε hε hne'
  refine ⟨Bt, hBt, j, Z, fun β => ⟨(hZ β).1, fun v hv => ((hZ β).2.2 v hv).1⟩, fun σ hσ v hv hk => ?_⟩
  obtain ⟨hs0, hslt⟩ := circ ε hε v hv
  have hk' : pointCoordinates₂ P σ k = ((ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * v))⁻¹ := eq_inv_of_mul_eq_one_left hk
  have hcrd : pointCoordinates₂ P σ = Function.update c k ((ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * v))⁻¹ :=
    funext fun l => by
      by_cases hl : l = k
      · subst hl; rw [Function.update_self]; exact hk'
      · rw [Function.update_of_ne hl]; exact hσ l hl
  have hb : σ ((Psw P k).toRingHom (muI δ k)) ≠ 0 := by
    change σ (P (rename (Equiv.swap 0 k) (muI δ k))) ≠ 0
    rw [muI, map_mul, rename_swap_rename_swap₂, rename_X, Equiv.swap_apply_left, map_mul, map_mul, char_eval, char_eval, hcrd]
    simp only [eval_X, Function.update_self]
    exact mul_ne_zero (inv_ne_zero hs0) (hne _ (hinv _ hs0 hslt))
  obtain ⟨χ, hχ⟩ := ext_loc _ σ hb
  have hχb : ∀ b, χ (algebraMap _ _ b) = σ b := fun b => AlgHom.congr_fun hχ b
  obtain ⟨β, hβ⟩ := hpt χ v hv (fun i => by
    change χ (ChartAtInfinity₂ (Psw P k) (X_zero_dvd_muI δ k) (MvPolynomial.X i)) = _
    rw [ChartAtInfinity₂, aeval_X]
    by_cases hi : i = 0
    · subst hi
      rw [Function.update_self]
      have ht : χ ↑(tU (Psw P k) (X_zero_dvd_muI δ k)) = ((ε : ℂ) * Complex.exp (2 * Real.pi * Complex.I * v))⁻¹ := by
        rw [coe_coordinate_unit_eq_algebraMap, hχb]
        change σ (P (rename (Equiv.swap 0 k) (MvPolynomial.X 0))) = _
        rw [rename_X, Equiv.swap_apply_left]; exact hk'
      simp [Equiv.swap_apply_left]
      rw [ht, inv_inv]
    · have hk2 : Equiv.swap 0 k i ≠ k := fun h => hi (by
        rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at h; exact h)
      rw [Function.update_of_ne hi, hχb]
      change σ (P (rename (Equiv.swap 0 k) (MvPolynomial.X i))) = _
      rw [rename_X]
      change pointCoordinates₂ P σ (Equiv.swap 0 k i) = _
      rw [hσ _ hk2]
      simp [Pi.single_eq_of_ne hi, Function.update_of_ne hk2])
  exact ⟨β, by rw [hβ, hyp χ, hχ]⟩

end LineChartLocalisation

theorem PeterssonGrowth.growLoc : PeterssonGrowth.GrowLoc := by
  intro hB F _ _ _ X Y _ f _ ω a _ u W hW _ hA hdom n P hinj hfin
  have := hdom
  rcases n with _ | e
  · exact ⟨1, one_ne_zero, fun k => k.elim0⟩
  · obtain ⟨δ, hδ, -, het⟩ := UniformisedCompactification.GenericEtaleMonic.gen_etale _ _ P.toRingHom hfin hinj 1 one_ne_zero
    exact ⟨δ, hδ, fun k c => ⟨fun s₀ ε hε hne => LineChartLocalisation.loc_fin hB u hW hA P hfin δ het k c s₀ ε hε hne,
      fun ε hε hne => LineChartLocalisation.loc_inf hB u hW hA P hfin δ het k c ε hε hne⟩⟩

end UnitaryCusps
end
end
section
set_option linter.unusedSectionVars false
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
namespace UnitaryCusps
variable [IwahoriModel.Rank]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace PeterssonStripGrowth

lemma form_unip (Z : Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) (E : Matrix BlockIndex₅ BlockIndex₅ ℂ)
    (hU : (1 + E)ᴴ * Sfm ℂ * (1 + E) = Sfm ℂ) (hsq : E * E = 0) (s : ℂ) :
    -(((1 + s • E) * Z)ᴴ * Sfm ℂ * ((1 + s • E) * Z)) =
      -(Zᴴ * Sfm ℂ * Z) + ((s.im : ℝ) : ℂ) • (((-2 * Complex.I) : ℂ) • (Zᴴ * (Sfm ℂ * E) * Z)) := by
  set S := Sfm ℂ with hS
  have h1 : Eᴴ * S + S * E + Eᴴ * S * E = 0 := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one] at hU
    have e : Eᴴ * S + S * E + Eᴴ * S * E = (1 + Eᴴ) * S * (1 + E) - S := by noncomm_ring
    rw [e, hU, sub_self]
  have h2 : Eᴴ * S * E = 0 := by
    have e : Eᴴ * S * E = (Eᴴ * S + S * E + Eᴴ * S * E) * E - S * (E * E) - Eᴴ * S * (E * E) := by
      noncomm_ring
    rw [e, h1, hsq]; simp
  have h3 : Eᴴ * S = -(S * E) := by
    have e : Eᴴ * S = (Eᴴ * S + S * E + Eᴴ * S * E) - S * E - Eᴴ * S * E := by abel
    rw [e, h1, h2]; abel
  have h4 : S * E * E = 0 := by rw [Matrix.mul_assoc, hsq, Matrix.mul_zero]
  have inner : (1 + star s • Eᴴ) * S * (1 + s • E) = S + (s - star s) • (S * E) := by
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, h3, neg_mul, h4,
      neg_zero, smul_zero, add_zero, smul_neg]
    rw [sub_smul]; abel
  have hc : ((1 + s • E) * Z)ᴴ * S * ((1 + s • E) * Z) = Zᴴ * ((1 + star s • Eᴴ) * S * (1 + s • E)) * Z := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Matrix.mul_assoc]
  have hs : s - star s = ((s.im : ℝ) : ℂ) * (2 * Complex.I) := by
    apply Complex.ext <;> simp
    ring
  rw [hc, inner, hs, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, neg_add, smul_smul]
  congr 1
  rw [← neg_smul]
  congr 1
  ring

lemma posSemidef_of_posDef_add_smul (A B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ) (hA : A.PosDef)
    (hAB : ∀ y : ℝ, 0 ≤ y → (A + (y : ℂ) • B).PosDef) : B.PosSemidef := by
  have hAh : Aᴴ = A := hA.1
  have hSh : (A + ((1 : ℝ) : ℂ) • B)ᴴ = A + ((1 : ℝ) : ℂ) • B := (hAB 1 zero_le_one).1
  have hBh : Bᴴ = B := by
    have : B = (A + ((1 : ℝ) : ℂ) • B) - A := by simp
    rw [this, Matrix.conjTranspose_sub, hSh, hAh]
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨hBh, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hI : (star x ⬝ᵥ (B *ᵥ x)).im = 0 := by
    have e := ArcDecayEstimates.herm_swap B hBh x x
    rw [Complex.ext_iff] at e
    simp only [Complex.star_def, Complex.conj_im] at e
    linarith [e.2]
  have ha := (posDef_iff_dotProduct_mulVec.1 hA).2 hx
  have ha' := (Complex.pos_iff.1 ha).1
  rw [Complex.nonneg_iff]
  refine ⟨?_, hI.symm⟩
  by_contra hb
  push Not at hb
  set a := (star x ⬝ᵥ (A *ᵥ x)).re
  set b := (star x ⬝ᵥ (B *ᵥ x)).re
  have hy : 0 ≤ a / (-b) := div_nonneg ha'.le (by simpa using hb.le)
  have h := (posDef_iff_dotProduct_mulVec.1 (hAB _ hy)).2 hx
  have h' := (Complex.pos_iff.1 h).1
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    Complex.add_re, Complex.re_ofReal_mul] at h'
  have hb0 : b ≠ 0 := hb.ne
  have e : a / (-b) * b = -a := by
    field_simp
  have h'' : 0 < a + a / (-b) * b := h'
  linarith

theorem peterssonFactor_le_unipotent_action {γ : GL BlockIndex₅ F} (hγ : IsUni γ) (hM : IsMon (γ.val - 1)) {P : InfiniteFrame F} (hP : IsNeg P)
    {s : ℂ} (hs : 0 ≤ s.im) : petF P ≤ petF (complexFrameAction (placewiseUnipotent (γ.val - 1) s) P) := by
  unfold petF
  refine Finset.prod_le_prod₀ (fun pl _ => ?_) fun pl _ => ?_
  · exact (Complex.pos_iff.1 (hP pl).det_pos).1.le
  set E := γ.val - 1 with hE
  have hU : (1 + E.map pl.embedding)ᴴ * Sfm ℂ * (1 + E.map pl.embedding) = Sfm ℂ := by
    have h := UnitaryCusps.Ctx.uni_at (A := γ.val) hγ pl
    have hT' : (γ.val).map pl.embedding = 1 + E.map pl.embedding := by
      ext i j; by_cases h : i = j <;> simp [hE, h]
    rwa [hT'] at h
  have hsq : E.map pl.embedding * E.map pl.embedding = 0 := by
    rw [← Matrix.map_mul, hM.2.1, Matrix.map_zero _ (map_zero _)]
  set B : Matrix (Fin IwahoriModel.Rank.r) (Fin IwahoriModel.Rank.r) ℂ := ((-2 * Complex.I) : ℂ) • ((P pl)ᴴ * (Sfm ℂ * E.map pl.embedding) * P pl) with hB
  have hform := fun t : ℂ => form_unip (P pl) (E.map pl.embedding) hU hsq t
  have hpd : ∀ y : ℝ, 0 ≤ y → (-((P pl)ᴴ * Sfm ℂ * P pl) + (y : ℂ) • B).PosDef := by
    intro y hy
    have h1 := hM.2.2 ((y : ℂ) * Complex.I) (by simpa using hy) P hP pl
    have h2 := hform ((y : ℂ) * Complex.I)
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one,
      mul_zero, add_zero] at h2
    simp only [complexFrameAction, placewiseUnipotent] at h1
    rw [h2] at h1
    exact h1
  have hBp := posSemidef_of_posDef_add_smul _ B (hP pl) hpd
  have hd := ArcDecayEstimates.det_mono _ B (hP pl) hBp s.im hs
  have h2 := hform s
  simp only [complexFrameAction, placewiseUnipotent]
  rw [h2]
  exact hd

lemma per_floor {ψ : ℂ → ℂ} (hper : ∀ w : ℂ, 0 ≤ w.im → ψ (w + 1) = ψ w) (w : ℂ) (hw : 0 ≤ w.im) :
    ψ (w - (⌊w.re⌋ : ℂ)) = ψ w := by
  let ψ' : ℂ → ℂ := fun w => if 0 ≤ w.im then ψ w else 0
  have hp : Function.Periodic ψ' 1 := fun v => by
    by_cases h : 0 ≤ v.im
    · have h' : 0 ≤ (v + 1).im := by simpa using h
      simp only [ψ', if_pos h, if_pos h']; exact hper v h
    · have h' : ¬ 0 ≤ (v + 1).im := by simpa using h
      simp only [ψ', if_neg h, if_neg h']
  have h := hp.sub_int_mul_eq (x := w) ⌊w.re⌋
  have him : 0 ≤ (w - (⌊w.re⌋ : ℂ)).im := by simpa using hw
  simpa [ψ', if_pos hw, if_pos him] using h

end PeterssonStripGrowth

theorem growth_of_monodromy (hMon : DiscMonodromyDichotomy F) : PGrowS F := by
  obtain ⟨C₀, -, hMo⟩ := hMon
  intro Γ Λ n hA k f hf hG Zf c γ harc hγ g one T hg hT hW
  have hIM := ((hMo Γ Λ n hA Zf c γ harc).2 hγ).1
  obtain ⟨d, hd⟩ := PeterssonGrowth.disc_bound hA.fg (majorant_polynomial_growth_along_disc F) hG
  refine ⟨c + 1, fun u hu hre => ?_⟩
  have hP : IsNeg (actF (cuspLeviMatrix g one T) (Zf u)) :=
    UnitaryCusps.Ctx.neg_act (UnitaryCusps.Ctx.uni_lev g hg one T (by omega)) (harc.neg u (by linarith))
  set Φ := ArcDecayEstimates.arcFr (γ.1.val - 1) (cuspLeviMatrix g one T) Zf u with hΦ
  set P := actF (cuspLeviMatrix g one T) (Zf u) with hPd
  set Q : InfiniteFrame F := fun pl => (γ.1.val - 1).map pl.embedding * actF (cuspLeviMatrix g one T) (Zf u) pl with hQ
  have hΦe : ∀ w, Φ w = P + w • Q := fun w => ArcDecayEstimates.arcFr_eq _ _ _ _ _
  have hneg : ∀ w : ℂ, 0 ≤ w.im → IsNeg (Φ w) := fun w hw => hIM.2.2 w hw _ hP
  have hdiff : DifferentiableOn ℂ Φ {v | 0 < v.im} := by
    let _ : NormedAddCommGroup (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) := Matrix.normedAddCommGroup
    let _ : NormedSpace ℂ (Matrix BlockIndex₅ (Fin IwahoriModel.Rank.r) ℂ) := Matrix.normedSpace
    have hL : Differentiable ℂ fun w : ℂ => P + w • Q := (differentiable_id.smul_const Q).const_add P
    exact hL.differentiableOn.congr fun w _ => hΦe w
  obtain ⟨C, hC0, hC⟩ := hd Φ hdiff fun v hv => hneg v (le_of_lt hv)
  have hp0 : 0 < petF P := ArcDecayEstimates.peterssonFactor_pos hP
  have hE : (1 : Matrix BlockIndex₅ BlockIndex₅ F) + (γ.1.val - 1) = (γ : GL BlockIndex₅ F).val := by abel
  have hper : ∀ w : ℂ, 0 ≤ w.im → f (Φ (w + 1)) = f (Φ w) := fun w h => by
    rw [hΦ, ArcDecayEstimates.arcFr_succ _ _ hIM.2.1, hE]
    exact hf.inv _ γ.2 _ (hneg w h)
  have hpk : 0 < petF P ^ k := pow_pos hp0 k
  set K := C / petF P ^ k with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨Real.sqrt K, d, fun w hw => ?_⟩
  have hy0 : 0 ≤ w.im := by linarith
  set w' := w - (⌊w.re⌋ : ℂ) with hw'
  have hf' : f (Φ w') = f (Φ w) := PeterssonStripGrowth.per_floor (ψ := fun v => f (Φ v)) hper w hy0
  have him : w'.im = w.im := by simp [hw']
  have hre' : w'.re = Int.fract w.re := by rw [hw', Complex.sub_re, Complex.intCast_re]; rfl
  have hr : |w'.re| ≤ 1 := by
    rw [hre', abs_of_nonneg (Int.fract_nonneg _)]; exact (Int.fract_lt_one _).le
  have h1 := hC w' (by rw [him]; exact hw) hr
  have hpm : petF P ≤ petF (Φ w') := PeterssonStripGrowth.peterssonFactor_le_unipotent_action (hA.uni γ γ.2) hIM hP (by rw [him]; exact hy0)
  have hpk' : petF P ^ k ≤ petF (Φ w') ^ k := pow_le_pow_left₀ hp0.le hpm k
  rw [hf', him] at h1
  have h2 : ‖f (Φ w)‖ ^ 2 * petF P ^ k ≤ C * w.im ^ d :=
    le_trans (mul_le_mul_of_nonneg_left hpk' (by positivity)) h1
  have h3 : ‖f (Φ w)‖ ^ 2 ≤ K * w.im ^ d := by
    rw [hK, div_mul_eq_mul_div, le_div_iff₀ hpk]; exact h2
  have hy1 : w.im ^ d ≤ (w.im ^ d) ^ 2 := by
    have : 1 ≤ w.im ^ d := one_le_pow₀ hw
    nlinarith
  have h4 : ‖f (Φ w)‖ ^ 2 ≤ (Real.sqrt K * w.im ^ d) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hK0]
    exact le_trans h3 (mul_le_mul_of_nonneg_left hy1 hK0)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h4

end UnitaryCusps
end
end
