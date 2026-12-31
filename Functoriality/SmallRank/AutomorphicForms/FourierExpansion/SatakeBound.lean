import Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinHypotheses
import Functoriality.SmallRank.AutomorphicForms.FourierExpansion.PartialWhittaker
import Functoriality.SmallRank.AutomorphicForms.FourierExpansion.UnramifiedHeckeOperators
import Functoriality.SmallRank.Adeles.ReductionTheory.SymplecticFiniteVolume
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.PureTensors
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red AdelicThetaCover
open CellEstimates.MirabolicSeriesAndConstantTerms (rowGrp Col NN map_rowGrp)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
  {Φ : GG F S0 n → ℂ} {χ : AddChar (AA F S0) ℂ}
theorem hl_perm {K : Type} [NormedCommRing K] {a b : GL (Fin n) K} (σ : Fin n → Fin n)
    (h1 : ∀ i j, a.val i j = (b⁻¹).val (σ j) (σ i)) (h2 : ∀ i j, (a⁻¹).val i j = b.val (σ j) (σ i)) : hl a ≤ hl b :=
  max_le ((mnorm_le_iff (glHeight_nonneg _)).2 fun i j => h1 i j ▸ (le_mnorm _ _ _).trans (le_max_right _ _))
    ((mnorm_le_iff (glHeight_nonneg _)).2 fun i j => h2 i j ▸ (le_mnorm _ _ _).trans (le_max_left _ _))
variable [NeZero n]
theorem ht_perm {a b : GG F S0 n} (σ : Fin n → Fin n)
    (h1 : ∀ i j, en a i j = en b⁻¹ (σ j) (σ i)) (h2 : ∀ i j, en a⁻¹ i j = en b (σ j) (σ i)) : adelicHeightGL a ≤ adelicHeightGL b := by
  rw [adelicHeightGL_eq_prod, adelicHeightGL_eq_prod]
  refine mul_le_mul (mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => glHeight_nonneg _) fun w _ => hl_perm σ
      (fun i j => congrArg (·.1.1 w) (h1 i j)) fun i j => congrArg (·.1.1 w) (h2 i j))
    (Finset.prod_le_prod₀ (fun _ _ => glHeight_nonneg _) fun w _ => hl_perm σ
      (fun i j => congrArg (·.1.2 w) (h1 i j)) fun i j => congrArg (·.1.2 w) (h2 i j))
    (Finset.prod_nonneg fun _ _ => glHeight_nonneg _) (Finset.prod_nonneg fun _ _ => glHeight_nonneg _))
    (finprod_le_finprod₀ (finite_mulSupport_localHeightGL _) (fun _ => glHeight_nonneg _) (finite_mulSupport_localHeightGL _) fun v => hl_perm σ
      (fun i j => congrArg (fun x => finiteAdeleEval v x.2) (h1 i j)) fun i j => congrArg (fun x => finiteAdeleEval v x.2) (h2 i j))
    (finprod_nonneg fun _ => glHeight_nonneg _)
    (mul_nonneg (Finset.prod_nonneg fun _ _ => glHeight_nonneg _) (Finset.prod_nonneg fun _ _ => glHeight_nonneg _))
def sq {A : Type} [CommRing A] (x : Fin n → A) : Sym n A := ⟨of fun i j => x i * x j, by ext i j; simp [mul_comm]⟩
def RapidDecay (Φ : GG F S0 n → ℂ) : Prop := ∀ N : ℕ, ∃ B, ∀ g : NormOneAdelicGL F S0 n, ∃ γ, ‖Φ g.1‖ * (1 + adelicHeightGL (rationalToAdelicGL₃ γ * g.1)) ^ N ≤ B
variable (v : Pf F S0)
open Classical in
def sing (y : Fv F v.1) : AA F S0 := (0, Af.mk' (fun u => Pi.single (M := fun u : Pf F S0 => Fv F u.1) v y u)
  ((eventually_cofinite_ne v).mono fun u hu => by simp [Pi.single_eq_of_ne hu]))
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red AdelicThetaCover
open CellEstimates.MirabolicSeriesAndConstantTerms (rowGrp Col NN map_rowGrp)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
  {Φ : GG F S0 n → ℂ} {χ : AddChar (AA F S0) ℂ} [NeZero n] {v : Pf F S0}
variable (v) in
def eV : GL (Fin n) (Fv F v.1) →* GG F S0 n := (MonoidHom.inr _ _).comp (embL v)
theorem eV_cont : Continuous (eV (n := n) v) := continuous_const.prodMk (continuous_finitePlaceEmbeddingGL v)
def tm (n : ℕ) [NeZero n] (m : ℕ) : Fin n → ℤ := cst (e0 n (m * n)) + fun _ => -(m : ℤ)
def st : GG F S0 n →* GG F S0 n := starGLHom.prodMap starGLHom
theorem st_st (g : GG F S0 n) : st (st g) = g := Prod.ext (starGL_starGL _) (starGL_starGL _)
theorem st_cont : Continuous (st : GG F S0 n → _) := starGL_cont.prodMap starGL_cont
theorem st_rat (γ : GL (Fin n) F) : st (rationalToAdelicGL₃ γ : GG F S0 n) = rationalToAdelicGL₃ (starGL γ) :=
  Prod.ext (map_starGL _ _).symm (map_starGL _ _).symm
theorem st_ht (g : GG F S0 n) : adelicHeightGL (st g) ≤ adelicHeightGL g := ht_perm Fin.rev (fun _ _ => rfl) fun _ _ => rfl
theorem star_mem_normOne {g : GG F S0 n} (h : g ∈ G1 F S0 _) : st g ∈ G1 F S0 _ := by
  have := mem_normOneAdelicGL_iff.1 (inv_mem h)
  rw [mem_normOneAdelicGL_iff, ← this]
  exact congrArg₂ (fun a b => semilocalAbs F S0 a * finiteAdelicAbs F S0 b) (starGL_det _) (starGL_det _)
theorem Aut.st (h : Aut Φ) : Aut fun g => Φ (st g) :=
  ⟨h.1.comp st_cont, fun γ g => by simp only [map_mul, st_rat, h.2]⟩
theorem RapidDecay.st (h : RapidDecay Φ) : RapidDecay fun g => Φ (st g) := fun N => by
  obtain ⟨B, hB⟩ := h N
  refine ⟨B, fun g => ?_⟩
  obtain ⟨γ, k⟩ := hB ⟨_, star_mem_normOne g.2⟩
  refine ⟨starGL γ, le_trans ?_ k⟩
  have := st_ht (rationalToAdelicGL₃ γ * Four.st g.1)
  rw [map_mul, st_st, st_rat] at this
  have := adelicHeightGL_pos (rationalToAdelicGL₃ (starGL γ) * g.1)
  gcongr
end LocalHarmonicAnalysis.Four
end
end
