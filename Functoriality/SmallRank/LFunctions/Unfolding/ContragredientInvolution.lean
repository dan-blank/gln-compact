import Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinStatements
import Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.E6
open AdelicSymplecticBasics
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H] [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H] {Γ : Subgroup H} [Countable Γ]
  {𝒩 : Set (Subgroup H)} {μ : Measure H} [μ.IsHaarMeasure] {D : Set H} {θ : H ≃ₜ* H}
theorem inv_mp (μ : Measure H) [μ.IsHaarMeasure] (h : ∀ x, θ (θ x) = x) : MeasurePreserving θ μ μ := by
  have := θ.isHaarMeasure_map μ
  have hm : Measurable θ := θ.continuous.measurable
  obtain ⟨c, hc, e⟩ := haar_eq_smul (μ.map θ) μ
  have e2 : μ = (c * c) • μ := by
    conv_lhs => rw [← Measure.map_id (μ := μ), show (id : H → H) = θ ∘ θ from funext fun x => (h x).symm,
      ← Measure.map_map hm hm, e, Measure.map_smul (hf := hm.aemeasurable), e, smul_smul]
  obtain ⟨K, hK, h1⟩ := exists_compact_mem_nhds (1 : H)
  have h0 : μ K ≠ 0 := (Measure.measure_pos_of_mem_nhds μ h1).ne'
  have e3 : μ K = ((c * c : ℝ≥0) : ℝ≥0∞) * μ K := congrArg (· K) e2
  have e4 : c * c = 1 := by
    have := (ENNReal.mul_left_inj h0 hK.measure_lt_top.ne).1 ((one_mul _).trans e3)
    exact_mod_cast this.symm
  have e5 : c = 1 := by
    have : (c : ℝ) * c = 1 := by exact_mod_cast e4
    have h2 := c.2
    ext; show (c : ℝ) = 1; nlinarith
  exact ⟨hm, by rw [e, e5, one_smul]⟩
theorem lint_θ (hD : IsFundamentalDomain Γ D μ) (h : ∀ x, θ (θ x) = x) (hΓ : ∀ x ∈ Γ, θ x ∈ Γ)
    {f : H → ℝ≥0∞} (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) :
    ∫⁻ g in D, f (θ g) ∂μ = ∫⁻ g in D, f g ∂μ := by
  have mp := inv_mp μ h
  have hD' : IsFundamentalDomain Γ (θ ⁻¹' D) μ :=
    hD.preimage_of_equiv (e := fun γ : Γ => (⟨θ γ.1, hΓ _ γ.2⟩ : Γ)) mp.quasiMeasurePreserving
      (Function.Involutive.bijective fun γ => Subtype.ext (h _)) fun γ x => by
        show θ (θ γ.1 * x) = γ.1 * θ x
        rw [map_mul, h]
  rw [hD.setLIntegral_eq hD' f fun γ x => hf _ γ.2 x,
    ← mp.setLIntegral_comp_preimage_emb θ.toHomeomorph.measurableEmbedding fun g => f (θ g)]
  simp only [h]
theorem eLp_θ (hD : IsFundamentalDomain Γ D μ) (h : ∀ x, θ (θ x) = x) (hΓ : ∀ x ∈ Γ, θ x ∈ Γ)
    {f : H → ℂ} (hf : ∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) :
    eLpNorm (f ∘ θ) 2 (μ.restrict D) = eLpNorm f 2 (μ.restrict D) := by
  have mp := inv_mp μ h
  have hD' : IsFundamentalDomain Γ (θ ⁻¹' D) μ :=
    hD.preimage_of_equiv (e := fun γ : Γ => (⟨θ γ.1, hΓ _ γ.2⟩ : Γ)) mp.quasiMeasurePreserving
      (Function.Involutive.bijective fun γ => Subtype.ext (h _)) fun γ x => by
        show θ (θ γ.1 * x) = γ.1 * θ x
        rw [map_mul, h]
  have hi : AEStronglyMeasurable (f ∘ θ) (μ.restrict D) ↔ AEStronglyMeasurable f (μ.restrict D) := by
    have he : MeasurableEmbedding θ := θ.toHomeomorph.measurableEmbedding
    rw [hD.aestronglyMeasurable_on_iff hD' (f := f) fun γ x => hf _ γ.2 x,
      ← (mp.restrict_preimage_emb he D).aestronglyMeasurable_comp_iff he,
      show (f ∘ θ) ∘ θ = f from funext fun x => congrArg f (h x)]
  by_cases hm : AEStronglyMeasurable f (μ.restrict D)
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hm, eLpNorm_of_not_aestronglyMeasurable (mt hi.1 hm)]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hi.2 hm),
    eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
  exact congrArg (· ^ _) (lint_θ (f := fun g => ‖f g‖ₑ ^ (2 : ℝ≥0∞).toReal) hD h hΓ fun γ hγ g => by
    simp only [hf γ hγ])
theorem C2_θ (hD : IsFundamentalDomain Γ D μ) (h : ∀ x, θ (θ x) = x) (hΓ : ∀ x ∈ Γ, θ x ∈ Γ)
    (hN : ∀ U ∈ 𝒩, ∃ U' ∈ 𝒩, LocallyCompactSpace U ∧ LocallyCompactSpace U' ∧ ∀ u, u ∈ U ↔ θ u ∈ U')
    {φ : H → ℂ} (hφ : φ ∈ C2 Γ 𝒩 μ D) : φ ∘ θ ∈ C2 Γ 𝒩 μ D := by
  obtain ⟨h1, h2, h3, h4⟩ := hφ
  have hc := h1.comp θ.continuous
  refine ⟨hc, fun γ hγ g => by simp [h2 _ (hΓ γ hγ)], memLp_iff.2 ?_, fun U hU ν E q g => ?_⟩
  · rw [eLp_θ hD h hΓ h2]; exact h3
  obtain ⟨U', hU', _, _, e⟩ := hN U hU
  let t : U ≃ₜ* U' :=
    { toFun := fun u => ⟨θ u.1, (e _).1 u.2⟩
      invFun := fun u => ⟨θ u.1, (e _).2 (by rw [h]; exact u.2)⟩
      left_inv := fun u => Subtype.ext (h _)
      right_inv := fun u => Subtype.ext (h _)
      map_mul' := fun a b => Subtype.ext (map_mul θ a.1 b.1)
      continuous_toFun := (θ.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (θ.continuous.comp continuous_subtype_val).subtype_mk _ }
  have := h4 U' hU' _ _ (q.iso (Γ' := Γ) t fun u => ⟨hΓ _, fun a => h u.1 ▸ hΓ _ a⟩) (θ g)
  rw [show (t : U → U') = t.toHomeomorph from rfl, integral_transport] at this
  simp only [Function.comp, map_mul]; exact this
def pull (θ : H → H) (ρ : Submodule ℂ (H → ℂ)) : Submodule ℂ (H → ℂ) := ρ.comap (LinearMap.funLeft ℂ ℂ θ)
theorem mem_pull {θ : H → H} {ρ : Submodule ℂ (H → ℂ)} {φ} : φ ∈ pull θ ρ ↔ φ ∘ θ ∈ ρ := Iff.rfl
theorem pull_pull (h : ∀ x, θ (θ x) = x) (ρ : Submodule ℂ (H → ℂ)) : pull θ (pull θ ρ) = ρ := by
  ext φ; rw [mem_pull, mem_pull, Function.comp_assoc, show θ ∘ θ = id from funext h]; rfl
theorem closed_θ (hD : IsFundamentalDomain Γ D μ) (h : ∀ x, θ (θ x) = x) (hΓ : ∀ x ∈ Γ, θ x ∈ Γ)
    (hN : ∀ U ∈ 𝒩, ∃ U' ∈ 𝒩, LocallyCompactSpace U ∧ LocallyCompactSpace U' ∧ ∀ u, u ∈ U ↔ θ u ∈ U')
    {ρ : Submodule ℂ (H → ℂ)} (hρ : ClosedInv Γ 𝒩 μ D ρ) : ClosedInv Γ 𝒩 μ D (pull θ ρ) := by
  have e : ∀ φ : H → ℂ, (φ ∘ θ) ∘ θ = φ := fun φ => funext fun x => by simp [h]
  refine ⟨fun φ hφ => e φ ▸ C2_θ hD h hΓ hN (hρ.1 hφ), fun g φ hφ => ?_, fun φ hφ ha => ?_⟩
  · have := hρ.2.1 (θ g) _ hφ
    rw [mem_pull]; convert this using 1; funext x; simp [rt, h]
  refine hρ.2.2 _ (C2_θ hD h hΓ hN hφ) fun ε hε => ?_
  obtain ⟨φ', h1, h2⟩ := ha ε hε
  refine ⟨_, h1, ?_⟩
  have h3 := e φ' ▸ C2_θ hD h hΓ hN (hρ.1 h1)
  rw [← eLp_θ hD h hΓ fun γ hγ g => by rw [Pi.sub_apply, hφ.2.1 γ hγ, h3.2.1 γ hγ]; rfl] at h2
  exact h2
theorem cusp_θ (hD : IsFundamentalDomain Γ D μ) (h : ∀ x, θ (θ x) = x) (hΓ : ∀ x ∈ Γ, θ x ∈ Γ)
    (hN : ∀ U ∈ 𝒩, ∃ U' ∈ 𝒩, LocallyCompactSpace U ∧ LocallyCompactSpace U' ∧ ∀ u, u ∈ U ↔ θ u ∈ U')
    {ρ : Submodule ℂ (H → ℂ)} (hρ : CuspRep Γ 𝒩 μ D ρ) : CuspRep Γ 𝒩 μ D (pull θ ρ) := by
  have e : pull θ (⊥ : Submodule ℂ (H → ℂ)) = ⊥ := eq_bot_iff.2 fun φ hφ => funext fun x => by
    simpa [h] using congrFun (show φ ∘ θ = 0 from hφ) (θ x)
  refine ⟨closed_θ hD h hΓ hN hρ.1, fun a => hρ.2.1 (by rw [← pull_pull h ρ, a, e]), fun σ h1 h2 => ?_⟩
  rcases hρ.2.2 (pull θ σ) (by
    rw [← pull_pull h ρ]; exact Submodule.comap_mono h1) (closed_θ hD h hΓ hN h2) with a | a
  · left; rw [← pull_pull h σ, a, e]
  · right; rw [← a, pull_pull h]
end abs
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {φ : NormOneAdelicGL F S0 n → ℂ}
theorem rad_star {A : Type} [CommRing A] {wt wt' : Fin n → ℤ}
    (h : ∀ i j, wt' i ≤ wt' j → wt j.rev ≤ wt i.rev) {u : GL (Fin n) A} (hu : Rad wt u.val) :
    Rad wt' (starGL u).val := fun i j hij => by
  rw [starGL_val, hu.inv (Units.inv_mul u) _ _ (h i j hij)]
  simp [Matrix.one_apply, eq_comm]
variable {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {f : AdelicMetaplecticGroup C M → ℂ}
end SymplecticTransfer.E6
