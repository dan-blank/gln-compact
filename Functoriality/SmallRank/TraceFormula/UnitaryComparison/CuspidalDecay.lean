import Functoriality.SmallRank.AutomorphicForms.FlathNumberField.TestFunctions
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.TraceFormula.UnitaryComparison.Statement
import Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.BlockAlgebra
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Functoriality.SmallRank.Assembly.AutomorphicComparison.IrreducibleSubquotients
import Functoriality.SmallRank.RepresentationTheory.UnitaryRepresentations.HilbertStatement
import Functoriality.SmallRank.Adeles.ReductionTheory.ProductFormulaRings
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (GA G1 Γ1 𝒩 finitePlaceEmbeddingGL rationalToAdelicGL₄ adelicUnipotentRadical res1 Cen)
open SymplecticTransfer (rt IntegralGLSubgroup Blocks)
noncomputable section
namespace UnitaryTraceComparison.ConstantTermAnalysis
variable {n : ℕ}
def rx {A ι ι' : Type} [CommRing A] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') :
    GL ι A →* GL ι' A := Units.map (Matrix.reindexAlgEquiv A A e).toMulEquiv.toMonoidHom
variable {K : Type} [Field K] [NumberField K]
def adelicPointsHom {ι : Type} [Fintype ι] [DecidableEq ι] : GL ι (LocalHarmonicAnalysis.FlathNumberField.AdeleRingProduct K) →* GA K ι :=
  MonoidHom.mk' LocalHarmonicAnalysis.FlathNumberField.tG fun a b => LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective (by simp only [map_mul, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self])
def aA (τ : Fin n → ℝ) : GA K (Fin n) := adelicPointsHom (LocalHarmonicAnalysis.FlathNumberField.aT τ)
def HasModerateGrowth₄ (μ : Measure (G1 K (Fin n))) (Φ : GA K (Fin n) → ℂ) : Prop :=
  ∀ (Ω : Set (G1 K (Fin n))) (ω Y : Set (GA K (Fin n))), IsCompact Ω → IsCompact ω → IsCompact Y →
    ∃ (C : ℝ) (p : ℕ), ∀ υ ∈ ω, ∀ k ∈ Y, ∀ (τ : Fin n → ℝ) (h : ℝ), 0 ≤ h → (∀ i, |τ i| ≤ h) →
      ∫⁻ x in Ω, ‖Φ (υ * aA τ * k * x.1)‖ₑ ∂μ ≤ ENNReal.ofReal (C * Real.exp h ^ p)
def rightConvolutionG1 (μ : Measure (G1 K (Fin n))) (α : G1 K (Fin n) → ℝ) (Φ : GA K (Fin n) → ℂ) (g : GA K (Fin n)) : ℂ :=
  ∫ x, (α x : ℂ) * Φ (g * x.1) ∂μ
def Fix (v : Pl K) (φ : GA K (Fin n) → ℂ) : Prop := ∀ k ∈ IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) φ = φ
def IsSphericalHeckeEigenvector₂ {v : Pl K} (σ : Rp (GLv (Fin n) v)) (y : σ.Y) (t : GLv (Fin n) v → ℂ) : Prop := y ≠ 0 ∧
  (∀ k ∈ IntegralGLSubgroup v (Fin n), σ.π k y = y) ∧ ∀ g, av (IntegralGLSubgroup v (Fin n)) g (fun x => σ.π x y) = t g • y
def SphericalHeckeActsByScalars₂ : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (V : Submodule ℂ (GA K (Fin n) → ℂ)) (s : ℂ)
  (μ : Measure (G1 K (Fin n))) (D : Set (G1 K (Fin n))) (𝒰 : Set (Subgroup (G1 K (Fin n)))), 0 < n → s.re = 0 →
  Cen V s → μ.IsHaarMeasure → SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D μ → SymplecticTransfer.CuspRep (Γ1 K (Fin n)) 𝒰 μ D (V.map res1) →
  SymplecticTransfer.IsRightInvariantSpace V ∧ (∀ φ ∈ V, Continuous φ) ∧
  (∀ α, Continuous α → HasCompactSupport α → ∀ φ ∈ V, rightConvolutionG1 μ α φ ∈ V) ∧
  ∀ v : Pl K, (∃ φ ∈ V, φ ≠ 0 ∧ Fix v φ) → ∃ t : GLv (Fin n) v → ℂ,
    (∀ φ ∈ V, Fix v φ → ∀ g, av (IntegralGLSubgroup v (Fin n)) g (fun x => rt (finitePlaceEmbeddingGL v x) φ) = t g • φ) ∧
    (∀ σ, IsLocalComponentGL V v σ → ∃ y, IsSphericalHeckeEigenvector₂ σ y t) ∧
    ∀ φ ∈ V, φ ≠ 0 → Fix v φ → ∃ (σ : Rp (GLv (Fin n) v)) (j : σ.Y →ₗ[ℂ] (GA K (Fin n) → ℂ)) (y : σ.Y),
      σ.Good ∧ (∀ y, j y ∈ V) ∧ (∀ g y, j (σ.π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) ∧ IsSphericalHeckeEigenvector₂ σ y t ∧ j y = φ
end UnitaryTraceComparison.ConstantTermAnalysis
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (GA G1 Γ1 𝒩 finitePlaceEmbeddingGL rationalToAdelicGL₄ adelicUnipotentRadical res1 Cen abI adelicDet)
open SymplecticTransfer (rt IntegralGLSubgroup Blocks)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct isClosedEmbedding_jG)
noncomputable section
namespace UnitaryTraceComparison.ConstantTermAnalysis
variable {n : ℕ} {β : Blocks n}
variable {K : Type} [Field K] [NumberField K]
theorem jG_adelicPointsHom {ι : Type} [Fintype ι] [DecidableEq ι] (g : GL ι (AdeleRingProduct K)) : jG (adelicPointsHom g) = g := LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self g
theorem adelicPointsHom_continuous {ι : Type} [Fintype ι] [DecidableEq ι] : Continuous (adelicPointsHom : GL ι (AdeleRingProduct K) → _) :=
  isClosedEmbedding_jG.isInducing.continuous_iff.2 (continuous_id.congr fun g => (jG_adelicPointsHom g).symm)
theorem logDet_localEmbedding {m : ℕ} (v : Pl K) (g : GLv (Fin m) v) :
    AutomorphicRepresentationsGL.tG (finitePlaceEmbeddingGL v g) = Real.log ‖g.val.det‖ / (m * AutomorphicRepresentationsGL.dK K) := by
  rw [AutomorphicRepresentationsGL.tG, AutomorphicRepresentationsGL.Loc.adelicDet_finiteEmbedding, AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, Fintype.card_fin]; rfl
end UnitaryTraceComparison.ConstantTermAnalysis
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter
open AutomorphicRepresentationsGL (GA G1 Γ1 𝒩 rationalToAdelicGL₄ adelicUnipotentRadical res1 Cen)
open SymplecticTransfer (rt Blocks IsQ Rad)
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct φK)
noncomputable section
namespace UnitaryTraceComparison.ConstantTermAnalysis.C
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
structure Base (μ : Measure (G1 K (Fin n))) (V : Submodule ℂ (GA K (Fin n) → ℂ))
    (T : V →ₗ[ℂ] (GA K (Fin n) → ℂ)) : Prop where
  cont : ∀ φ, Continuous (T φ)
  gr : ∀ φ, HasModerateGrowth₄ μ (T φ)
  eqv : ∀ g (φ ψ : V), ψ.1 = rt g φ.1 → T ψ = rt g (T φ)
  cv : ∀ α, Continuous α → HasCompactSupport α → ∀ φ ψ : V, ψ.1 = rightConvolutionG1 μ α φ.1 → T ψ = rightConvolutionG1 μ α (T φ)
variable {μ : Measure (G1 K (Fin n))} {V : Submodule ℂ (GA K (Fin n) → ℂ)} {T : V →ₗ[ℂ] (GA K (Fin n) → ℂ)}
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] {Γ U : Subgroup H}
  [LocallyCompactSpace U] [Countable Γ] {ν : Measure U} {E : Set U}
theorem Base.ne (B : Base μ V T) (hV : SymplecticTransfer.IsRightInvariantSpace V) {φ g} (h : T φ g ≠ 0) : ∃ φ, T φ 1 ≠ 0 :=
  ⟨⟨_, hV g _ φ.2⟩, by rw [B.eqv g φ _ rfl]; simpa [rt] using h⟩
end UnitaryTraceComparison.ConstantTermAnalysis.C
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter
open AutomorphicRepresentationsGL (GA G1 Γ1 𝒩 rationalToAdelicGL₄ adelicUnipotentRadical res1 Cen)
open SymplecticTransfer (rt Blocks IsQ Rad)
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct φK)
noncomputable section
namespace UnitaryTraceComparison.ConstantTermAnalysis.C
open AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem embedding_real_scalar_fin_eq_torus_const (t : ℝ) : jG (scA (aI t) : GA K (Fin n)) = LocalHarmonicAnalysis.FlathNumberField.aT fun _ => t :=
  Units.ext (Matrix.ext fun a b => by
    show _ = Matrix.diagonal (fun _ => (LocalHarmonicAnalysis.FlathNumberField.eA t : AdeleRingProduct K)) a b
    rw [← LocalHarmonicAnalysis.FlathNumberField.vI_aI_eq_eA]
    refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => ?_) (fun w => ?_) ?_
    · show Matrix.diagonal _ a b = _
      simp only [Matrix.diagonal_apply]; split_ifs <;> rfl
    · show Matrix.diagonal _ a b = _
      simp only [Matrix.diagonal_apply]; split_ifs <;> rfl
    · show Matrix.diagonal _ a b = _
      simp only [Matrix.diagonal_apply]; split_ifs <;> rfl)
theorem abs_tG_aA_le (hn : 0 < n) {τ : Fin n → ℝ} {h : ℝ} (hτ : ∀ i, |τ i| ≤ h) : |tG (aA τ : GA K _)| ≤ h := by
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin n)
  have e : Real.log (abI (adelicDet (aA τ : GA K _))) = dK K * ∑ i, τ i := by
    rw [← LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA]
    exact (LocalHarmonicAnalysis.FlathNumberField.adK χ).Ld_aT_eq_mul_sum τ
  have d : (0 : ℝ) < dK K := by exact_mod_cast dK_pos (K := K)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [tG, e, Fintype.card_fin, mul_comm (n : ℝ), mul_div_mul_left _ _ d.ne', abs_div, abs_of_pos n0, div_le_iff₀ n0]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hτ i).trans ?_)
  simp [mul_comm]
variable {μ : Measure (G1 K (Fin n))} {V : Submodule ℂ (GA K (Fin n) → ℂ)} {s : ℂ} {D : Set (G1 K (Fin n))}
  {𝒰 : Set (Subgroup (G1 K (Fin n)))}
theorem two (hn : 0 < n) (c : Fin n) (hc : ∃ b, c < b) : ∃ β : Blocks n, 1 < β.r ∧
    ∀ a, β.wt a = (if a ≤ c then 1 else 0) - 1 := by
  obtain ⟨b, hb⟩ := hc
  refine ⟨ConstantTermBlocks.SymplecticTransfer.Blocks.cut (ConstantTermBlocks.SymplecticTransfer.Blocks.triv hn) (i := ⟨0, Nat.one_pos⟩) ⟨c, rfl⟩ ⟨⟨b, rfl⟩, hb⟩,
    Nat.lt_succ_self 1, fun a => ?_⟩
  exact (ConstantTermBlocks.SymplecticTransfer.cut_wt (β := ConstantTermBlocks.SymplecticTransfer.Blocks.triv hn) (i := ⟨0, Nat.one_pos⟩) ⟨a, rfl⟩).trans (sub_zero _)
end UnitaryTraceComparison.ConstantTermAnalysis.C
end
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement MeasureTheory DefiniteUnitaryGroup Filter
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (rt IntegralGLSubgroup Blocks)
noncomputable section
namespace UnitaryTraceComparison.ConstantTermAnalysis
open SymplecticTransfer (mem_integralGLSubgroup)
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K} {β : Blocks n}
theorem reindex_mem_integralGL {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') {k : GLv ι v}
    (h : k ∈ IntegralGLSubgroup v ι) : rx e k ∈ IntegralGLSubgroup v ι' :=
  mem_integralGLSubgroup.2 ⟨fun _ _ => (mem_integralGLSubgroup.1 h).1 _ _, fun _ _ => (mem_integralGLSubgroup.1 h).2 _ _⟩
end
end UnitaryTraceComparison.ConstantTermAnalysis
end
end
section
open scoped Topology Classical InnerProductSpace ComplexConjugate
open MeasureTheory Filter
open SymplecticTransfer LocalHarmonicAnalysis EisensteinContinuation.N
noncomputable section
namespace UnitaryTraceComparison.CuspidalHeckePairing
theorem inner_apply_eq_heckeEigenvalue_mul {G : Type} [Group G] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : G →* (E ≃ₗᵢ[ℂ] E)) {U : Subgroup G} (hf : ∀ g, (dc U g).Finite) {ψ : E} (h0 : ψ ≠ 0)
    (hψ : ∀ u ∈ U, ρ u ψ = ψ) {t : G → ℂ} (ht : ∀ g, av U g (fun x => ρ x ψ) = t g • ψ) {a : E}
    (ha : ∀ u ∈ U, ρ u a = a) (g : G) : ⟪ψ, ρ g a⟫_ℂ = t g * ⟪ψ, a⟫_ℂ := by
  have adj : ∀ g x y, ⟪x, ρ g y⟫_ℂ = ⟪ρ g⁻¹ x, y⟫_ℂ := fun g x y => by
    rw [← (ρ g).inner_map_map (ρ g⁻¹ x), show ρ g (ρ g⁻¹ x) = ρ (g * g⁻¹) x by rw [map_mul]; rfl]; simp
  let R : Representation ℂ G E := ⟨⟨fun g => (ρ g).toLinearEquiv.toLinearMap, by rw [map_one]; rfl⟩, fun a b => by
    simp only [map_mul]; rfl⟩
  have k : ∀ a, (∀ u ∈ U, ρ u a = a) → ∀ g, ⟪a, ρ g ψ⟫_ℂ = t g * ⟪a, ψ⟫_ℂ := fun a ha g => by
    have := Gl.invariant_map_doubleCosetAverage (ρ := R) (hf g) (innerₛₗ ℂ a) (fun u hu x => by
      show ⟪a, ρ u x⟫_ℂ = ⟪a, x⟫_ℂ
      rw [adj, ha _ (inv_mem hu)]) hψ
    refine this.symm.trans ?_
    show ⟪a, av U g (fun x => ρ x ψ)⟫_ℂ = _
    rw [ht, inner_smul_right]
  have e : conj (t g⁻¹) = t g := by
    have h1 := k ψ hψ g
    rw [adj, ← inner_conj_symm, k ψ hψ, map_mul, inner_conj_symm] at h1
    exact mul_right_cancel₀ (inner_self_ne_zero.2 h0) h1
  rw [adj, ← inner_conj_symm, k a ha, map_mul, inner_conj_symm, e]
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)}
def ip (μ : Measure H) (D : Set H) (A ψ : H → ℂ) : ℂ := ∫ y in D, A y * conj (ψ y) ∂μ
variable (hD : IsFundamentalDomain Γ D μ)
include hD
theorem innerProduct_eq_inner_completion (A ψ : C2S Γ μ D 𝒩) :
    ip μ D A.1 ψ.1 = ⟪jH (cuspidalL2Space_closed_invariant hD) ψ, jH (cuspidalL2Space_closed_invariant hD) A⟫_ℂ := by
  rw [inner_hilbertEmbedding]
  exact integral_congr_ae ((jH_ae_eq_restrict (cuspidalL2Space_closed_invariant hD) ψ).mono fun y hy => by simp only [hy])
theorem hecke {G : Type} [Group G] (p : G →* H) {U : Subgroup G} (hf : ∀ g, (dc U g).Finite) {ψ : H → ℂ}
    (c : ψ ∈ C2 Γ 𝒩 μ D) (h0 : ψ ≠ 0) (hψ : ∀ u ∈ U, rt (p u) ψ = ψ) {t : G → ℂ}
    (ht : ∀ g, av U g (fun x => rt (p x) ψ) = t g • ψ) {A : H → ℂ} (cA : A ∈ C2 Γ 𝒩 μ D)
    (ha : ∀ u ∈ U, rt (p u) A = A) (g : G) : ip μ D (rt (p g) A) ψ = t g * ip μ D A ψ := by
  have hW := cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD
  have fx : ∀ (φ : C2S Γ μ D 𝒩), (∀ u ∈ U, rt (p u) φ.1 = φ.1) → ∀ u ∈ U,
      ((hsρ hW hD).comp p) u (jH hW φ) = jH hW φ := fun φ h u hu =>
    (π0_j hW hD _ φ).trans (congrArg _ (Subtype.ext (h u hu)))
  have := inner_apply_eq_heckeEigenvalue_mul ((hsρ hW hD).comp p) hf (ψ := jH hW ⟨ψ, c⟩) (t := t)
    (fun e => h0 (congrArg Subtype.val (hilbertEmbedding_injective hW hD (e.trans (map_zero _).symm)))) (fx _ hψ) (fun g => by
      have e : av U g (fun x => rtL hW (p x) ⟨ψ, c⟩) = t g • ⟨ψ, c⟩ :=
        Subtype.ext ((Gl.linearMap_doubleCosetAverage (hf g) (C2S Γ μ D 𝒩).subtype fun x => rtL hW (p x) ⟨ψ, c⟩).trans (ht g))
      rw [← map_smul, ← e, Gl.linearMap_doubleCosetAverage (hf g)]
      exact congrArg _ (funext fun x => π0_j hW hD _ _)) (fx ⟨A, cA⟩ ha) g
  rw [← innerProduct_eq_inner_completion hD] at this
  refine .trans ?_ this
  exact (innerProduct_eq_inner_completion hD (rtL hW (p g) ⟨A, cA⟩) ⟨ψ, c⟩).trans (congrArg _ (π0_j hW hD _ _).symm)
theorem ex_fix (sp : SpecAbs Γ 𝒩 μ D) {A : H → ℂ} (cA : A ∈ C2 Γ 𝒩 μ D) (h0 : A ≠ 0) (J : Subgroup H)
    (hJ : IsCompact (J : Set H)) (ha : ∀ u ∈ J, rt u A = A) :
    ∃ σ, CuspRep Γ 𝒩 μ D σ ∧ ∃ ψ ∈ σ, ip μ D A ψ ≠ 0 ∧ ∀ u ∈ J, rt u ψ = ψ := by
  have hW := cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD
  have := mt (sp A cA) h0
  push Not at this
  obtain ⟨σ, hσ, φ, hφ, ne⟩ := this
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  let ν : Measure J := Measure.haarMeasure ⊤
  have p1 : IsProbabilityMeasure ν := ⟨by simpa using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts J))⟩
  obtain ⟨m, -⟩ := integral_smul_rep_jH_eq_jH_conv hσ.1 hD ν (j := Subtype.val) (α := fun _ => 1) continuous_subtype_val continuous_const
    (.of_compactSpace _) ⟨φ, hφ⟩
  obtain ⟨m', e⟩ := integral_smul_rep_jH_eq_jH_conv hW hD ν (j := Subtype.val) (α := fun _ => 1) continuous_subtype_val continuous_const
    (.of_compactSpace _) ⟨φ, hσ.1.1 hφ⟩
  refine ⟨σ, hσ, _, m, ?_, fun u hu => funext fun g => ?_⟩
  · have k : ∀ x : J, ⟪jH hW ⟨A, cA⟩, (1 : ℂ) • π0 hW x.1 (jH hW ⟨φ, hσ.1.1 hφ⟩)⟫_ℂ =
        ⟪jH hW ⟨A, cA⟩, jH hW ⟨φ, hσ.1.1 hφ⟩⟫_ℂ := fun x => by
      rw [one_smul, ← (hsρ hW hD x.1).inner_map_map (jH hW ⟨A, cA⟩) (jH hW ⟨φ, hσ.1.1 hφ⟩)]
      congr 1
      exact ((π0_j hW hD x.1 ⟨A, cA⟩).trans (congrArg (jH hW) (Subtype.ext (a2 := ⟨A, cA⟩) (ha _ x.2)))).symm
    rw [innerProduct_eq_inner_completion hD ⟨A, cA⟩ ⟨_, m'⟩, ← e, ← inner_conj_symm, ← integral_inner (integrable_smul_rep_apply hW hD ν continuous_subtype_val
      continuous_const (.of_compactSpace _) _)]
    simp only [k]
    rw [integral_const, probReal_univ, one_smul, inner_conj_symm, ← innerProduct_eq_inner_completion hD]
    exact ne
  · simp only [rt, WhittakerL2Bounds.conv, mul_assoc]
    exact integral_mul_left_eq_self (μ := ν) (fun x : J => 1 * φ (g * x.1)) ⟨u, hu⟩
end UnitaryTraceComparison.CuspidalHeckePairing
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter Matrix
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (GA G1 Γ1 𝒩 finitePlaceEmbeddingGL rationalToAdelicGL₄ adelicUnipotentRadical res1 Cen abI adelicDet)
open SymplecticTransfer (rt IntegralGLSubgroup Blocks)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct isClosedEmbedding_jG IsNormOneEmbedding KD adK ArchimedeanCompletionProduct pF ComapUnipotentRadical)
noncomputable section
namespace UnitaryTraceComparison.ConstantTermAnalysis
variable {n : ℕ} {β : Blocks n} {K : Type} [Field K] [NumberField K]
abbrev j1 (K : Type) [Field K] [NumberField K] (n : ℕ) : G1 K (Fin n) →* GL (Fin n) (AdeleRingProduct K) :=
  jG.comp (G1 K (Fin n)).subtype
theorem hd (χ : ArchimedeanCompletionProduct K →ₐ[ℝ] ℂ) (n : ℕ) : IsNormOneEmbedding (adK χ) (j1 K n) (Γ1 K (Fin n)) := by
  have ld : ∀ g : GA K (Fin n), (adK χ).LogDet₂ (jG g) = 0 ↔ g ∈ G1 K (Fin n) := fun g => by
    rw [LocalHarmonicAnalysis.FlathNumberField.AD.LogDet₂, LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, AutomorphicRepresentationsGL.mem_normOneSubgroup]
    show LocalHarmonicAnalysis.FlathNumberField.LogIdeleNorm _ = 0 ↔ _
    rw [LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI]
    exact ⟨Real.eq_one_of_pos_of_log_eq_zero (AutomorphicRepresentationsGL.ideleNorm_pos₂ _), fun h => by rw [h, Real.log_one]⟩
  exact ⟨isClosedEmbedding_jG.comp AutomorphicRepresentationsGL.isClosed_normOneSubgroup.isClosedEmbedding_subtypeVal, fun g => ⟨fun ⟨h, e⟩ => e ▸ (ld _).2 h.2,
      fun h => ⟨⟨LocalHarmonicAnalysis.FlathNumberField.tG g, (ld _).1 (by rwa [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self])⟩, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self g⟩⟩, fun h => AutomorphicRepresentationsGL.mem_Γ1.trans
      (exists_congr fun γ => isClosedEmbedding_jG.injective.eq_iff.symm)⟩
end UnitaryTraceComparison.ConstantTermAnalysis
end
end
