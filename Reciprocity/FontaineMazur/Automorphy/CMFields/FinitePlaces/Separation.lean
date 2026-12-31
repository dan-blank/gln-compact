import Reciprocity.FontaineMazur.Automorphy.CMFields.Induction
import Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Mackey
import Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.InertiaConjugates
import Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Independence

open NumberField Filter Topology
open scoped Pointwise

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ w : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ} {π : AutomorphicRepresentationsGL.UC F} [Correspondence]

omit [Correspondence] in
theorem exists_near_character_ne (isOpen : IsOpen (galois F : Set CharactersWithLocalConditions.G)) {p : Nat.Primes} {j : ℕ} {x y : CharactersWithLocalConditions.G} {v : Place F} (carries : Carries p x v)
    (ne : x⁻¹ * y ∉ galois F) {φ : (chosen p).group} (deg : HasDegree j φ) (mem : x⁻¹ * φ * x ∈ galois F) {V : Set CharactersWithLocalConditions.G} (hV : V ∈ 𝓝 φ.val) :
    ∃ ψ : (chosen p).group, HasDegree j ψ ∧ ψ.val ∈ V ∧ ∃ χ : CharactersWithLocalConditions.G → ℂ, IsFiniteCharacter (galois F) χ ∧ χ (x⁻¹ * ψ * x) ≠ χ (y⁻¹ * ψ * y) := by
  have := (WeilDeligneTheory.ptV F v).max
  have near := isOpen.eventually_mem (galois F).one_mem
  have t₁ : Tendsto (fun ι : CharactersWithLocalConditions.G => (x⁻¹ * y)⁻¹ * ι * (x⁻¹ * y)) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by group)
  have t₂ : Tendsto (fun ι : CharactersWithLocalConditions.G => φ.val * (x * ι * x⁻¹)) (𝓝 1) (𝓝 φ.val) := Continuous.tendsto' (by fun_prop) _ _ (by group)
  obtain ⟨χ, hχ, ι, ⟨m₁, m₂, m₃⟩, inert, differ⟩ := exists_character_ne F (WeilDeligneTheory.ptV F v).P (galois_eq F ▸ ne)
    (near.and ((t₁.eventually near).and (t₂.eventually_mem hV)))
  rw [← galois_eq] at hχ
  obtain same | other := eq_or_ne (χ (x⁻¹ * φ * x)) (χ (y⁻¹ * φ * y))
  swap
  · exact ⟨φ, deg, mem_of_mem_nhds hV, χ, hχ, other⟩
  have moved : x * ι * x⁻¹ ∈ (chosen p).ideal.inertia CharactersWithLocalConditions.G := fun z => by
    change _ ∈ (chosen p).ideal
    rw [carries, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    simpa [smul_sub, mul_smul] using inert (x⁻¹ • z)
  refine ⟨φ * ⟨_, Ideal.inertia_le_stabilizer _ moved⟩, deg.mul (j := 0) fun z => by rw [pow_zero, pow_one]; exact inv_mem moved z, m₃, χ, hχ, ?_⟩
  change χ (x⁻¹ * (φ.val * (x * ι * x⁻¹)) * x) ≠ χ (y⁻¹ * (φ.val * (x * ι * x⁻¹)) * y)
  rw [show x⁻¹ * (φ.val * (x * ι * x⁻¹)) * x = x⁻¹ * φ * x * ι by group, Independence.mul_right hχ _ m₁,
    show y⁻¹ * (φ.val * (x * ι * x⁻¹)) * y = y⁻¹ * φ * y * ((x⁻¹ * y)⁻¹ * ι * (x⁻¹ * y)) by group, Independence.mul_right hχ _ m₂, ← same]
  exact fun e => differ (mul_left_cancel₀ ((Independence.ne_zero_iff hχ).2 mem) e).symm

end FontaineMazurTheory.Automorphy.CMFields
