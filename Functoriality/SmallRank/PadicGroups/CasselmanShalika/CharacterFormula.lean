import Functoriality.SmallRank.PadicGroups.CasselmanShalika.WeylCharacterFormula
import Mathlib.RingTheory.Jacobson.Ring
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n} {μ ν : Fin n → ℤ} {M : Type} [AddCommGroup M] [Module ℂ M]
theorem rootReflection_add (h : a ≠ b) : rf h (μ + ν) = rf h μ + rf h ν := funext fun i => wt_add _
theorem rf_map_zsmul (h : a ≠ b) (k : ℤ) : rf h (k • μ) = k • rf h μ := funext fun i => by
  simp only [rf, Pi.smul_apply]; cases τ h (.inl i) <;> simp [wtL]
theorem rootReflection_basisVector (h : a ≠ b) (c) : rf h (ev c) = ev (τ h c) := funext fun i => by
  rw [rf, wt_ev]; simp only [ev, ← (τ h).eq_symm_apply, show (τ h).symm = τ h from rfl, τ_swap]
theorem rf_eq_self_of_wtL_eq (h : a ≠ b) (e : wtL μ a = wtL μ b) : rf h μ = μ := funext fun i => by simp [rf_apply_eq_sub_weight_mul, e]
theorem wt_zsmul (k : ℤ) (i) : wtL (k • μ) i = k * wtL μ i := by cases i <;> simp [wtL]
theorem split (h : a ≠ b) (μ : Fin n → ℤ) : ∃ (k : ℤ) (z : _), wtL z a = wtL z b ∧ μ = z + k • ev a := by
  by_cases e : b = a.swap
  · exact ⟨wtL μ a, μ + -wtL μ a • ev a, by
      simp only [e, wt_add, wt_zsmul, doubledWeight_swap, wt_ev, if_true]; ring, by simp⟩
  · exact ⟨wtL μ a - wtL μ b, μ + -(wtL μ a - wtL μ b) • ev a, by
      simp only [e, h.symm, wt_add, wt_zsmul, wt_ev, if_true, if_false]; ring, by simp only [neg_smul, neg_add_cancel_right]⟩
def rA (h : a ≠ b) : LA n →ₐ[ℂ] LA n := AddMonoidAlgebra.lift ℂ _ _
  ⟨⟨fun μ => xx (rf h μ.toAdd), by simp [rf_eq_self_of_wtL_eq h (μ := 0) (by cases a <;> cases b <;> simp [wtL]), laurentMonomial_zero₃]⟩,
    fun _ _ => by simp [rootReflection_add, monomial_xx_map_add]⟩
theorem rA_monomial_eq_monomial_rf (h : a ≠ b) (μ) : rA h (xx μ) = xx (rf h μ) := lift_laurentMonomial _ _
theorem exists_t [FiniteDimensional ℂ M] (act : LA n →ₐ[ℂ] Module.End ℂ M) {W : M} (hW : W ≠ 0) :
    ∃ (t : Fin n → ℂˣ) (l : M →ₗ[ℂ] ℂ), l ≠ 0 ∧ (∀ x y, l (act x y) = laurentEval t x * l y) ∧
      ∀ x (c : ℂ), act x W = c • W → laurentEval t x = c := by
  let : Module (LA n) M := Module.compHom M act.toRingHom
  have sm : ∀ (x : LA n) (y : M), x • y = act x y := fun _ _ => rfl
  have : IsScalarTower ℂ (LA n) M := ⟨fun c x y => by simp [sm]⟩
  have : Module.Finite (LA n) M := .of_restrictScalars_finite ℂ _ _
  have : AddMonoid.FG (Fin n → ℤ) := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal (LinearMap.ker (LinearMap.toSpanSingleton (LA n) M W))
    fun e => hW (by simpa using (Ideal.eq_top_iff_one _).1 e)
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing ℂ (LA n ⧸ m)
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ (LA n ⧸ m)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let φ : LA n →ₐ[ℂ] ℂ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ m)
  have k : ∀ x, φ x = 0 ↔ x ∈ m := fun x => by simp [φ, Ideal.Quotient.eq_zero_iff_mem]
  let g : Multiplicative (Fin n → ℤ) →* ℂ := ⟨⟨fun μ => φ (xx μ.toAdd), by simp [laurentMonomial_zero₃]⟩, fun _ _ => by simp [monomial_xx_map_add]⟩
  have ht : ∀ x, laurentEval (fun i => g.toHomUnits (.ofAdd (ev (.inl i)))) x = φ x := laurentRing_induction_on_monomial
    (fun μ => by rw [eva_monomial_eq_character, ← hom_χ]; rfl) (fun x y p q => by simp only [map_add, p, q])
    fun c x p => by simp only [map_smul, p]
  obtain ⟨l, l0, hl⟩ := ((m • ⊤ : Submodule (LA n) M).restrictScalars ℂ).exists_le_ker_of_lt_top
    (lt_top_iff_ne_top.2 fun z => by
      obtain ⟨r, r1, r2⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m (⊤ : Submodule (LA n) M)
        Module.Finite.fg_top fun y _ => (Submodule.eq_top_iff'.1 z y :)
      exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem (le (r2 W trivial)) r1)))
  refine ⟨fun i => g.toHomUnits (.ofAdd (ev (.inl i))), l, l0, fun x y => ?_, fun x c h => ?_⟩
  · have h0 : (x - algebraMap ℂ _ (φ x)) • y ∈ (m • ⊤ : Submodule (LA n) M) :=
      Submodule.smul_mem_smul ((k _).1 (by rw [map_sub, AlgHom.commutes]; exact sub_self _)) trivial
    have : l (act (x - algebraMap ℂ _ (φ x)) y) = 0 := hl h0
    rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, map_sub, sub_eq_zero, Module.algebraMap_end_apply, map_smul] at this
    rw [ht]; exact this
  · have := (k (x - algebraMap ℂ _ c)).2 (le (show act (x - algebraMap ℂ _ c) W = 0 by
      rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, h, Module.algebraMap_end_apply, sub_self]))
    rw [map_sub, AlgHom.commutes, sub_eq_zero] at this
    rw [ht]; exact this
end LocalHarmonicAnalysis.CasselmanShalikaSymplectic
