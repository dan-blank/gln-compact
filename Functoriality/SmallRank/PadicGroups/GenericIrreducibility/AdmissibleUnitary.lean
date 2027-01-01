import Functoriality.SmallRank.PadicGroups.GenericIrreducibility.TensorProductSchurLemma
import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.LiftedRadicals
import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.UnipotentModulus
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal TensorProduct
noncomputable section
namespace SymplecticTransfer.GenericIrreducibility
open AdelicSymplecticBasics G1 G4
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {M : Mp n v ψ} {𝔣 : Fam n v} {l : 𝔣.Ch} {lam : Fin n → ℤ}
theorem mod_eq {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {V K : Subgroup G} (hV : IsClosed (V : Set G)) (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G))
    {τ m p : G} (hk : τ * (m⁻¹ * p) * τ⁻¹ ∈ K) {c c' : ℝ≥0} (h : IsMod V p c) (h' : IsMod V m c') : c = c' := by
  let s := K.comap (MulAut.conj τ).toMonoidHom
  have so : IsOpen (s : Set G) := ho.preimage (f := fun g => τ * g * τ⁻¹) (by fun_prop)
  have sc : IsCompact (s : Set G) := by
    convert hc.image (f := fun g => τ⁻¹ * g * τ) (by fun_prop) using 1
    ext g
    exact ⟨fun h => ⟨_, h, by simp [mul_assoc]⟩, by rintro ⟨x, hx, rfl⟩; simpa [s, mul_assoc] using hx⟩
  have us : m⁻¹ * p ∈ s := hk
  obtain ⟨μ, _, a⟩ := h
  obtain ⟨μ', _, a'⟩ := h'
  have : LocallyCompactSpace V := hV.isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨d, d0, rfl⟩ := haar_eq_smul μ μ'
  replace a := a s so.measurableSet
  replace a' := a' s so.measurableSet
  have e : {x : V | p⁻¹ * x.1 * p ∈ (s : Set _)} = {x | m⁻¹ * x.1 * m ∈ (s : Set _)} := by
    ext x
    show _ ∈ s ↔ _ ∈ s
    rw [show p⁻¹ * x.1 * p = (m⁻¹ * p)⁻¹ * (m⁻¹ * x.1 * m) * (m⁻¹ * p) by group, s.mul_mem_cancel_right us,
      s.mul_mem_cancel_left (inv_mem us)]
  rw [e, Measure.smul_apply, Measure.smul_apply, a'] at a
  have n0 : μ' {x | x.1 ∈ (s : Set _)} ≠ 0 :=
    (so.preimage continuous_subtype_val).measure_ne_zero _ ⟨1, one_mem s⟩
  have n1 : μ' {x | x.1 ∈ (s : Set _)} ≠ ⊤ :=
    (hV.isClosedEmbedding_subtypeVal.isCompact_preimage sc).measure_ne_top
  simp only [ENNReal.smul_def, smul_eq_mul, ← mul_assoc] at a
  have := (ENNReal.mul_left_inj n0 n1).1 a
  rw [mul_comm, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_inj] at this
  exact (mul_right_cancel₀ d0 this).symm
variable [TopologicalSpace M.G] [IsTopologicalGroup M.G] [T2Space M.G]
end SymplecticTransfer.GenericIrreducibility
