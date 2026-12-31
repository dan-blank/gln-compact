import Functoriality.SmallRank.GaloisRepresentations.Adequacy.DihedralCase
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.InducedWeights
section

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace AutomorphyLifting.Y
open AutomorphyLifting.E AutomorphyLifting.X
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil HasCongruentHeckePolynomials GaloisPatchingTheorem
namespace TensorTrivialOnNormalPart
open PolarisedDeformation.mh1
variable {l m c : ℕ} [Fact l.Prime]

lemma irr_span {k : Type} [Field k] {n : ℕ} {H : Subgroup G} {ρ : Rep n k}
    (sp : Submodule.span k ((fun g : G => (ρ g).val) '' H) = ⊤) : Irr H ρ := by
  intro V hV
  by_cases h0 : V = ⊥
  · exact Or.inl h0
  right
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff V).1 h0
  have all : ∀ X : Matrix (Fin n) (Fin n) k, X *ᵥ v ∈ V := fun X => by
    have hX : X ∈ Submodule.span k ((fun g : G => (ρ g).val) '' H) := by rw [sp]; trivial
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      exact hV g hg v hv
    | zero => simp
    | add x y _ _ a b => rw [Matrix.add_mulVec]; exact V.add_mem a b
    | smul a x _ b => rw [Matrix.smul_mulVec]; exact V.smul_mem a b
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra z
    push Not at z
    exact v0 (funext z)
  rw [eq_top_iff]
  intro w _
  have : (Matrix.vecMulVec w (Pi.single i (v i)⁻¹)) *ᵥ v = w := by
    rw [Matrix.vecMulVec_mulVec]
    ext j
    simp [hi]
  rw [← this]
  exact all _

end TensorTrivialOnNormalPart
end AutomorphyLifting.Y
end
end
