import Motives.AbelianVarieties.Weights.Representation.Semisimple
import Motives.AbelianVarieties.Weights.SatoTate.BaseChange

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicGLn.Factors
open Module Function Weights.Rep Representation

variable {k G V W : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {τ : Representation k G W}

def incl (A : Subrepresentation ρ) : A.toRepresentation.IntertwiningMap ρ := ⟨A.toSubmodule.subtype, fun _ => rfl⟩

theorem exists_retract (h : τ.IsSemisimpleRepresentation) {f : ρ.IntertwiningMap τ} (inj : Injective f) :
    ∃ g : τ.IntertwiningMap ρ, ∀ v, g (f v) = v := by
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule τ).1 h
  obtain ⟨g, e⟩ := IsSemisimpleModule.extension_property (IntertwiningMap.equivLinearMapAsModule ρ τ f) inj .id
  exact ⟨(IntertwiningMap.equivLinearMapAsModule τ ρ).symm g, LinearMap.congr_fun e⟩

def equivOfIsCompl {A B : Subrepresentation ρ} (h : IsCompl A B) : (A.toRepresentation.prod B.toRepresentation).Equiv ρ :=
  .mk (Submodule.prodEquivOfIsCompl _ _ (.of_eq (congrArg Subrepresentation.toSubmodule h.inf_eq_bot)
    (congrArg Subrepresentation.toSubmodule h.sup_eq_top))) fun g => LinearMap.ext fun x => (map_add (ρ g) x.1.1 x.2.1).symm

variable [FiniteDimensional k V] [FiniteDimensional k W]

theorem semisimple_of_separates (h : ∀ v ≠ 0, ∃ (W : Type) (_ : AddCommGroup W) (_ : Module k W)
    (τ : Representation k G W) (f : ρ.IntertwiningMap τ), τ.IsSemisimpleRepresentation ∧ f v ≠ 0) :
    ρ.IsSemisimpleRepresentation := by
  have : IsArtinian (MonoidAlgebra k G) ρ.asModule := isArtinian_of_tower k inferInstance
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule, IsArtinian.isSemisimpleModule_iff_jacobson, eq_bot_iff]
  intro v hv
  by_contra ne
  obtain ⟨W, _, _, τ, f, ss, n⟩ := h v ne
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule τ).1 ss
  have := Module.le_comap_jacobson (IntertwiningMap.equivLinearMapAsModule ρ τ f) hv
  rw [IsSemisimpleModule.jacobson_eq_bot] at this
  exact n this

theorem mem_eigs {f : End k V} {z : k} : z ∈ eigs f ↔ ∃ v ≠ 0, f v = z • v := by
  rw [eigs, Polynomial.mem_roots f.charpoly_monic.ne_zero, ← End.hasEigenvalue_iff_isRoot_charpoly, End.hasEigenvalue_iff,
    Submodule.ne_bot_iff]
  simp [and_comm]

theorem eigs_subset {f : ρ.IntertwiningMap τ} (inj : Injective f) (g : G) : eigs (ρ g) ⊆ eigs (τ g) := fun z h => by
  obtain ⟨v, ne, e⟩ := mem_eigs.1 h
  exact mem_eigs.2 ⟨f v, (map_ne_zero_iff f inj).2 ne, by rw [← f.isIntertwining, e, map_smul]⟩

end AutomorphicGLn.Factors
