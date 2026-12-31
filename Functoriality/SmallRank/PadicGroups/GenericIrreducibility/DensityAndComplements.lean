import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.TensorRepresentation
import Functoriality.SmallRank.PadicGroups.MetaplecticCover.SiegelCharacter
import Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.CentralCharacter
import Mathlib.RingTheory.SimpleModule.Basic
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.GenericIrreducibility
open AdelicSymplecticBasics G1 G4
section abs
variable {H V : Type} [Group H] [AddCommGroup V] [Module ℂ V]
theorem dens (π : Representation ℂ H V) (hn : Nontrivial V)
    (hi : ∀ W : Submodule ℂ V, (∀ h, ∀ ξ ∈ W, π h ξ ∈ W) → W = ⊥ ∨ W = ⊤)
    (hs : ∀ T : Module.End ℂ V, (∀ h x, T (π h x) = π h (T x)) → ∃ c : ℂ, ∀ x, T x = c • x)
    (A : Module.End ℂ V) (S : Finset V) :
    ∃ r ∈ Submodule.span ℂ (Set.range π), ∀ x ∈ S, A x = r x := by
  let R : Subalgebra ℂ (Module.End ℂ V) := (Submodule.span ℂ (Set.range π)).toSubalgebra
    (Submodule.subset_span ⟨1, map_one _⟩) fun a b ha hb => by
      have := Submodule.mul_mem_mul ha hb
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨h, rfl⟩, rfl⟩
      exact ⟨g * h, map_mul _ _ _⟩
  have hπ : ∀ h, π h ∈ R := fun h => Submodule.subset_span ⟨h, rfl⟩
  have : IsSimpleModule R V := by
    refine { eq_bot_or_eq_top := fun W => ?_ }
    have := hi (W.restrictScalars ℂ) fun h ξ hξ => W.smul_mem ⟨_, hπ h⟩ hξ
    simpa using this
  let f : Module.End (Module.End R V) V :=
    { toFun := A
      map_add' := map_add A
      map_smul' := fun T x => by
        obtain ⟨c, hc⟩ := hs (T.restrictScalars ℂ) fun h x => T.map_smul ⟨_, hπ h⟩ x
        have hc' : ∀ x, T x = c • x := hc
        change A (T x) = T (A x)
        rw [hc', hc', map_smul] }
  obtain ⟨r, hr⟩ := jacobson_density f S
  exact ⟨r.1, r.2, hr⟩
end abs
end SymplecticTransfer.GenericIrreducibility
