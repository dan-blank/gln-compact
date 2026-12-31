import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Functoriality.SmallRank.Statements.RamanujanSelbergGL2.AdelicForm
import Functoriality.SmallRank.Statements.RamanujanSelbergGL2.DefinitionProperties
import Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.CuspFormTransport
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
def CenAt {𝕜 H : Type} [RCLike 𝕜] [Group H] (j : G2 𝕜 →* H) (φ : H → ℂ) : Prop :=
  (∀ z : 𝕜ˣ, ∃ c : ℂ, ∀ g, φ (g * j (diag z z)) = c * φ g) ∧ ∀ g, Continuous fun h => φ (g * j h)
def IsCuspOfIsCuspForm : Prop := SanDom → ∀ (F : Type) [Field F] [NumberField F] (φ : G F → ℂ), RamanujanSelbergGL2.IsCuspForm φ → φ ≠ 0 → IsCusp φ
def BH2 : Prop := Calc → ∀ (H : Type) [Group H] (j : G2 ℝ →* H) (φ : H → ℂ) (c : ℂ), CenAt j φ →
  (∀ k : G2 ℝ, k.val ∈ specialOrthogonalGroup (Fin 2) ℝ → ∀ g, φ (g * j k) = φ g) →
  (∀ g, RamanujanSelbergGL2.IsEigenH2 (fun z => φ (g * j (RamanujanSelbergGL2.point z.re z.im))) c) → ContDiffTwoAlong j φ ∧ ∀ g, casimir (lie j) φ g = c * φ g
def BH3 : Prop := Calc → ∀ (H : Type) [Group H] (j : G2 ℂ →* H) (φ : H → ℂ) (c : ℂ), CenAt j φ →
  (∀ k : G2 ℂ, k.val ∈ specialUnitaryGroup (Fin 2) ℂ → ∀ g, φ (g * j k) = φ g) →
  (∀ g, RamanujanSelbergGL2.IsEigenH3 (fun p => φ (g * j (RamanujanSelbergGL2.point ⟨p 0, p 1⟩ (p 2)))) c) →
  ContDiffTwoAlong j φ ∧ ∀ g, 2 * casimir (lieHol j) φ g + 2 * casimir (lieAnti j) φ g = c * φ g
def BEnd : Prop := IsoA → IsoB → IsoC → LocF → IsCuspOfIsCuspForm → SanDom → Calc → BH2 → BH3 → ∀ (K : Type) [Field K] [NumberField K],
  (RamA K → RamanujanSelbergGL2.RamanujanFor K ∧ RamanujanSelbergGL2.RamanujanUnramifiedFor K) ∧ (SelbergRealAdelic K → RamanujanSelbergGL2.SelbergRealFor K) ∧
  (SelbergComplexAdelic K → RamanujanSelbergGL2.SelbergComplexFor K)
def IsoD : Prop := IsoB → SanDom → ∀ (K : Type) [Field K] [NumberField K] (e : G K ≃ₜ* AdelicGLTwo₄ K) (φ : AdelicGLTwo₄ K → ℂ), IsE e → IsAdelicCuspFormGLTwo φ →
  IsCusp fun g => φ (e g)
end GT
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace AdeleQuotientUnipotent
variable {F : Type} [Field F] [NumberField F]
abbrev Prn (F : Type) [Field F] [NumberField F] : AddSubgroup (Ad F) := AdeleRing.principalSubgroup (𝓞 F) F
instance : Countable (Prn F) := by
  have : Countable F := inferInstance
  exact (Set.countable_range (algebraMap F (Ad F))).to_subtype
instance : BorelSpace (Ad F) := ⟨rfl⟩
end AdeleQuotientUnipotent
end GT
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace AdeleQuotientUnipotent
open AutomorphicRepresentationsGL hiding IsCusp
def rot (p q : ℝ) (h : p ^ 2 + q ^ 2 = 1) : G2 ℝ :=
  ⟨!![p, -q; q, p], !![p, q; -q, p], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith⟩
variable {H : Type} [Group H] (j : G2 ℝ →* H) (φ : H → ℂ)
end AdeleQuotientUnipotent
end GT
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
set_option linter.unusedVariables false
noncomputable section
namespace GT
namespace AdeleQuotientUnipotent
open AutomorphicRepresentationsGL hiding IsCusp
abbrev M4 := Fin 2 → Fin 2 → ℝ
def RealMatrixDet (x : M4) : ℝ := x 0 0 * x 1 1 - x 0 1 * x 1 0
def MoebiusImageOfI (x : M4) : ℂ := (((x 0 0 * x 1 0 + x 0 1 * x 1 1) / (x 1 0 ^ 2 + x 1 1 ^ 2) : ℝ) : ℂ) +
  ((RealMatrixDet x / (x 1 0 ^ 2 + x 1 1 ^ 2) : ℝ) : ℂ) * I
def DetPowerLift (f : ℂ → ℂ) (s : ℂ) (x : M4) : ℂ := exp (s * ((Real.log (RealMatrixDet x) / 2 : ℝ) : ℂ)) * f (MoebiusImageOfI x)
def NegFirstRow (x : M4) : M4 := fun i k => (if i = 0 then (-1 : ℝ) else 1) * x i k
variable {H : Type} [Group H] (j : G2 ℝ →* H) (φ : H → ℂ)
end AdeleQuotientUnipotent
end GT
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open NumberField.InfinitePlace.Completion
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
namespace LocalEmbeddingComparison
open Cus
variable {K : Type} [Field K] [NumberField K]
theorem rad_eq : LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicUnipotentRadicalGL₂ 2 K wt = (adelicUnipotentRadical K (Fin 2) wt).subgroupOf (G1 K (Fin 2)) := Subgroup.ext fun u => by
  rw [LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicUnipotentRadicalGL, Subgroup.mem_subgroupOf, AutomorphicRepresentationsGL.mem_adelicUnipotentRadical]
  refine ⟨fun h => ⟨fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eR w), fun w => h.map (LocalHarmonicAnalysis.FlathNumberField.eC w), h.map (RingHom.snd _ _)⟩,
    fun h a b hab => ?_⟩
  refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (h.1 w a b hab).trans ?_) (fun w => (h.2.1 w a b hab).trans ?_)
    ((h.2.2 a b hab).trans ?_) <;> simp only [Matrix.one_apply] <;> split_ifs <;> rfl
theorem exQ : ∃ ν E, SymplecticTransfer.IsQ (Γ1 K (Fin 2)) ((adelicUnipotentRadical K (Fin 2) wt).subgroupOf (G1 K (Fin 2))) ν E :=
  rad_eq (K := K) ▸ LocalHarmonicAnalysis.StrongMultiplicityOne₂.quot wt
theorem wt_mem : (adelicUnipotentRadical K (Fin 2) wt).subgroupOf (G1 K (Fin 2)) ∈ 𝒩 K (Fin 2) := ⟨0, ⟨1, by decide⟩, rfl⟩
theorem map_diag' {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (a : Aˣ) :
    GeneralLinearGroup.map f (diag a a) = GeneralLinearGroup.scalar (Fin 2) (Units.map f.toMonoidHom a) :=
  Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [diag])
def zI (z : (Ad K)ˣ) : IdeleGroup₃ K :=
  ((fun w => Units.map ((ringEquivRealOfIsReal w.2).toRingHom.comp (evI w.1)).toMonoidHom z,
    fun w => Units.map ((ringEquivComplexOfIsComplex w.2).toRingHom.comp (evI w.1)).toMonoidHom z),
    Units.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeles₄ K)).toMonoidHom z)
variable {e : G K ≃ₜ* AdelicGLTwo₄ K}
theorem e_diag (hE : IsE e) (z : (Ad K)ˣ) : e (diag z z) = scA (zI z) :=
  Prod.ext (Prod.ext (funext fun w => ((hE _).1 w).trans (map_diag' _ z))
    (funext fun w => ((hE _).2.1 w).trans (map_diag' _ z))) (((hE _).2.2).trans (map_diag' _ z))
theorem cusp_G1 (hE : IsE e) (hS : SanDom) (h1 : ∀ γ, e (GeneralLinearGroup.map (algebraMap K (Ad K)) γ) = rationalToAdelicGL₄ K _ γ)
    {φ : AdelicGLTwo₄ K → ℂ} (hφ : IsAdelicCuspFormGLTwo φ) (μ : Measure (Ad K)) [μ.IsAddHaarMeasure] (D : Set (Ad K))
    (hD : IsAddFundamentalDomain (AdeleRing.principalSubgroup (𝓞 K) K) D μ) (y : G1 K (Fin 2)) :
    ∫ x in D, φ (e (n x) * y.1) ∂μ = 0 := by
  obtain ⟨ν, E, q⟩ := exQ (K := K)
  have h0 := hφ.cusp _ wt_mem ν E q y
  obtain ⟨hν, hF, -, -⟩ := q
  have : BorelSpace (Ad K) := ⟨rfl⟩
  obtain ⟨μ₀, a1, a2, a3⟩ := transfer (Phi hE) (Phi_add hE) (AdeleRing.principalSubgroup (𝓞 K) K)
    ((Γ1 K (Fin 2)).subgroupOf _) (Phi_mem hE h1) ν E hν hF
  have f0 : ∫ x in Phi hE ⁻¹' E, φ (e (n x) * y.1) ∂μ₀ = 0 :=
    (a3.setIntegral_preimage_emb (Phi hE).measurableEmbedding (fun u => res1 φ (u.1 * y)) E).trans h0
  refine ((hS K).2 μ₀ μ _ D a2 hD).2.2 _ (hφ.cont.comp ((e.continuous.comp n_cont).mul continuous_const))
    (fun a x => ?_) f0
  rw [n_add, map_mul, ← map_n, h1, mul_assoc]
  exact hφ.inv _ _
end LocalEmbeddingComparison
end GT
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open NumberField.InfinitePlace.Completion
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open AdelicSymplecticBasics (Pl Fv)
open LocalEmbeddingComparison Cus in
theorem isoD : IsoD := fun hB hS K _ _ e φ hE hφ => by
  obtain ⟨h1, -, -, -, -⟩ := hB K e hE
  refine ⟨hφ.cont.comp e.continuous, fun γ g => ?_, fun z => ?_, ?_, ?_, ?_⟩
  · show φ (e (_ * g)) = φ (e g)
    rw [map_mul, h1]
    exact hφ.inv γ _
  · obtain ⟨c, hc⟩ := hφ.cen (zI z)
    exact ⟨c, fun g => by
      show φ (e (diag z z * g)) = c * φ (e g)
      rw [map_mul, e_diag hE, hc]⟩
  · obtain ⟨C, hC⟩ := hφ.bdd
    exact ⟨C, fun g => hC _⟩
  · intro μ _ D hD g
    obtain ⟨c, hc⟩ := hφ.cen (aI (tG (e g)))
    have h := cusp_G1 hE hS h1 hφ μ D hD (pj (e g))
    have : ∀ x, φ (e (n x * g)) = c * φ (e (n x) * (pj (e g)).1) := fun x => by
      have a : e (n x * g) = scA (aI (tG (e g))) * (e (n x) * (pj (e g)).1) := by
        rw [map_mul, ← mul_assoc, AutomorphicRepresentationsGL.adelicScalar_comm, mul_assoc, adelicScalar_mul_normOneProj]
      rw [a, hc]
    simp only [this]
    rw [integral_const_mul, h, mul_zero]
  · intro h
    exact hφ.ne (funext fun g => by simpa using congrFun h (e.symm g))
end GT
end
end
