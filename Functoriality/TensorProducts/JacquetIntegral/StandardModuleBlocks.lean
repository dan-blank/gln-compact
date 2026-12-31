import Functoriality.TensorProducts.JacquetIntegral.LimitsAlongLine
import Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
import Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalTransfers
import Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Functoriality.Statements.ArchimedeanParameters.StandardModules
import Functoriality.Statements.ArchimedeanParameters.CuspFormStatement
import Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
import Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.RadialAverage
import Functoriality.SmallRank.RealGroups.JacquetIntegrals.SchurComplement
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.J.StandardModuleBlocks₂

section lgjs2
open Set


theorem exists_determining_points_of_finrank_le {X : Type} : ∀ (d : ℕ) (U : Submodule ℂ (X → ℂ)), FiniteDimensional ℂ U → Module.finrank ℂ U ≤ d →
    ∃ (n : ℕ) (x : Fin n → X), ∀ s ∈ U, (∀ j, s (x j) = 0) → s = 0 := by
  intro d
  induction d with
  | zero =>
    intro U _ hd
    refine ⟨0, Fin.elim0, fun s hs _ => ?_⟩
    have : U = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    rw [this] at hs
    exact (Submodule.mem_bot ℂ).1 hs
  | succ d ih =>
    intro U _ hd
    by_cases h : ∀ s ∈ U, s = 0
    · exact ⟨0, Fin.elim0, fun s hs _ => h s hs⟩
    push Not at h
    obtain ⟨s₀, hs₀, h0⟩ := h
    obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 h0
    let U' : Submodule ℂ (X → ℂ) := U ⊓ LinearMap.ker (LinearMap.proj z₀ : (X → ℂ) →ₗ[ℂ] ℂ)
    have hle : U' ≤ U := inf_le_left
    have : FiniteDimensional ℂ U' := Submodule.finiteDimensional_of_le hle
    have hlt : U' < U := lt_of_le_of_ne hle fun e => by
      have h1 : s₀ ∈ U' := e ▸ hs₀
      exact hz₀ (by simpa [U'] using h1.2)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    obtain ⟨n, x, hx⟩ := ih U' ‹_› (by omega)
    refine ⟨n + 1, Fin.cons z₀ x, fun s hs hz => hx s ⟨hs, ?_⟩ fun j => ?_⟩
    · exact LinearMap.mem_ker.2 (by simpa using hz 0)
    · simpa using hz j.succ

theorem exists_interpolation_points_of_finiteDimensional {X : Type} (U : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ U] :
    ∃ (n : ℕ) (x : Fin n → X) (ℓ : Fin n → X → ℂ), (∀ j, ℓ j ∈ U) ∧ ∀ s ∈ U, ∀ z, s z = ∑ j, s (x j) * ℓ j z := by
  obtain ⟨n, x, hx⟩ := exists_determining_points_of_finrank_le _ U ‹_› le_rfl
  let ev : U →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun s j => (s : X → ℂ) (x j)
      map_add' := fun s t => rfl
      map_smul' := fun c s => rfl }
  have inj : LinearMap.ker ev = ⊥ := LinearMap.ker_eq_bot'.2 fun s hs => Subtype.ext (hx s s.2 fun j => congrFun hs j)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective ev inj
  refine ⟨n, x, fun j => (L (Pi.single j 1) : X → ℂ), fun j => (L _).2, fun s hs z => ?_⟩
  have e1 : (⟨s, hs⟩ : U) = L (ev ⟨s, hs⟩) := by rw [← LinearMap.comp_apply, hL, LinearMap.id_apply]
  have e2 : ev ⟨s, hs⟩ = ∑ j, s (x j) • (Pi.single j 1 : Fin n → ℂ) := by
    ext i
    simp [ev, Finset.sum_apply, Pi.single_apply]
  have := congrArg (fun u : U => (u : X → ℂ) z) e1
  simp only at this
  rw [this, e2, map_sum]
  simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

section interp
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type}
def Ind (T : Finset ι) (Φ : (∀ i, G i) → ℂ) : Prop := ∀ i ∈ T, ∀ (g : ∀ i, G i) z, Φ (Function.update g i z) = Φ g
def SlicesMemSubmodule₂ (U : ∀ i, Submodule ℂ (G i → ℂ)) (T : Finset ι) (Φ : (∀ i, G i) → ℂ) : Prop :=
  ∀ i ∉ T, ∀ y : ∀ i, G i, (fun z => Φ (Function.update y i z)) ∈ U i
def PartialProductGenerators₂ (U : ∀ i, Submodule ℂ (G i → ℂ)) (T : Finset ι) : Set ((∀ i, G i) → ℂ) :=
  {F | ∃ (u : ∀ i, G i → ℂ) (Φ : (∀ i, G i) → ℂ), (∀ i ∈ T, u i ∈ U i) ∧ Ind T Φ ∧ SlicesMemSubmodule₂ U T Φ ∧
    F = fun g => (∏ i ∈ T, u i (g i)) * Φ g}

theorem generators_subset_span_insert (U : ∀ i, Submodule ℂ (G i → ℂ)) (hU : ∀ i, FiniteDimensional ℂ (U i)) {T : Finset ι} {i₀ : ι}
    (hi : i₀ ∉ T) : PartialProductGenerators₂ U T ⊆ Submodule.span ℂ (PartialProductGenerators₂ U (insert i₀ T)) := by
  rintro F ⟨u, Φ, hu, hI, hS, rfl⟩
  have := hU i₀
  obtain ⟨n, x, ℓ, hℓ, hexp⟩ := exists_interpolation_points_of_finiteDimensional (U i₀)
  have key : ∀ g, Φ g = ∑ j, Φ (Function.update g i₀ (x j)) * ℓ j (g i₀) := by
    intro g
    have := hexp _ (hS i₀ hi g) (g i₀)
    simpa only [Function.update_eq_self] using this
  have e : (fun g => (∏ i ∈ T, u i (g i)) * Φ g) = ∑ j, fun g =>
      (∏ i ∈ insert i₀ T, Function.update u i₀ (ℓ j) i (g i)) * Φ (Function.update g i₀ (x j)) := by
    funext g
    rw [Finset.sum_apply, key g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.prod_insert hi, Function.update_self]
    have hp : ∏ i ∈ T, Function.update u i₀ (ℓ j) i (g i) = ∏ i ∈ T, u i (g i) :=
      Finset.prod_congr rfl fun i hiT => by
        have ne : i ≠ i₀ := fun h => hi (h ▸ hiT)
        rw [Function.update_of_ne ne]
    rw [hp]
    ring
  rw [e]
  refine Submodule.sum_mem _ fun j _ => Submodule.subset_span
    ⟨Function.update u i₀ (ℓ j), fun g => Φ (Function.update g i₀ (x j)), ?_, ?_, ?_, rfl⟩
  · intro i hi'
    rcases Finset.mem_insert.1 hi' with rfl | h
    · rw [Function.update_self]; exact hℓ j
    · have ne : i ≠ i₀ := fun e => hi (e ▸ h)
      rw [Function.update_of_ne ne]; exact hu i h
  · intro i hi' g z
    rcases Finset.mem_insert.1 hi' with rfl | h
    · simp only [Function.update_idem]
    · have ne : i ≠ i₀ := fun e => hi (e ▸ h)
      show Φ (Function.update (Function.update g i z) i₀ (x j)) = Φ (Function.update g i₀ (x j))
      rw [Function.update_comm ne]
      exact hI i h _ z
  · intro i hi' y
    have ne : i ≠ i₀ := fun e => hi' (e ▸ Finset.mem_insert_self _ _)
    have hT : i ∉ T := fun h => hi' (Finset.mem_insert_of_mem h)
    have := hS i hT (Function.update y i₀ (x j))
    simpa only [Function.update_comm ne] using this

theorem interp (U : ∀ i, Submodule ℂ (G i → ℂ)) (hU : ∀ i, FiniteDimensional ℂ (U i)) (F : (∀ i, G i) → ℂ)
    (hF : ∀ (y : ∀ i, G i) i, (fun z => F (Function.update y i z)) ∈ U i) :
    F ∈ Submodule.span ℂ {Φ | ∃ u : ∀ i, G i → ℂ, (∀ i, u i ∈ U i) ∧ Φ = fun g => ∏ i, u i (g i)} := by
  have step : ∀ T : Finset ι, F ∈ Submodule.span ℂ (PartialProductGenerators₂ U T) := by
    intro T
    refine Finset.induction_on T ?_ ?_
    · exact Submodule.subset_span ⟨fun _ _ => 1, F, by simp, by simp [Ind], fun i _ y => hF y i, by funext g; simp⟩
    · intro i₀ T hi ih
      exact Submodule.span_le.2 (generators_subset_span_insert U hU hi) ih
  refine Submodule.span_le.2 ?_ (step Finset.univ)
  rintro _ ⟨u, Φ, hu, hI, -, rfl⟩
  have hc : ∀ g g' : ∀ i, G i, Φ g = Φ g' := by
    intro g g'
    have : ∀ S : Finset ι, Φ g = Φ (fun i => if i ∈ S then g' i else g i) := by
      intro S
      refine Finset.induction_on S (by simp) ?_
      intro a S ha ih
      rw [ih]
      have e : (fun i => if i ∈ insert a S then g' i else g i) =
          Function.update (fun i => if i ∈ S then g' i else g i) a (g' a) := by
        funext i
        by_cases h : i = a
        · subst h; simp
        · rw [Function.update_of_ne h]; simp [h]
      rw [e, hI a (Finset.mem_univ a)]
    simpa using this Finset.univ
  by_cases hne : Nonempty (∀ i, G i)
  · obtain ⟨g₀⟩ := hne
    have : (fun g => (∏ i ∈ Finset.univ, u i (g i)) * Φ g) = Φ g₀ • fun g => ∏ i, u i (g i) := by
      funext g; rw [hc g g₀]; simp [mul_comm]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, fun i => hu i (Finset.mem_univ i), rfl⟩)
  · have : (fun g => (∏ i ∈ Finset.univ, u i (g i)) * Φ g) = 0 := funext fun g => absurd ⟨g⟩ hne
    rw [this]; exact Submodule.zero_mem _
end interp

end lgjs2

end FontaineMazurTheory.J.StandardModuleBlocks₂
