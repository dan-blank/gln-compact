import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.IdeleNorm
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.InductionMackey
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
theorem kummerB (H : Subgroup G) (r : Qb) (r0 : r ≠ 0) (h : ∀ g ∈ H, g (r ^ 2) = r ^ 2) :
    ∃ θ : H →* ℂˣ, ∀ g : H, (θ g = 1 ∧ (g : G) r = r) ∨ (θ g = -1 ∧ (g : G) r = -r) := by
  have a : ∀ g : H, (g : G) r = r ∨ (g : G) r = -r := fun g =>
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, h g g.2])
  have n : -r ≠ r := fun e => r0 (by linear_combination (-1 / 2 : Qb) * e)
  refine ⟨MonoidHom.mk' (fun g => if (g : G) r = r then 1 else -1) fun g g' => ?_, fun g => ?_⟩
  · rcases a g with e | e <;> rcases a g' with e' | e' <;> simp [e, e', n]
  · rcases a g with e | e <;> simp [e, n]
theorem conj_ex (k : Fld) (v : InfinitePlace k) : ∃ (c : G) (φ : Qb →+* ℂ), IsConjAt k v c ∧
    (∀ x : k, φ x = v.embedding x) ∧ ∀ z, φ (c z) = starRingEnd ℂ (φ z) := by
  obtain ⟨ψ, h⟩ := exists_ext k v.embedding
  obtain ⟨c, hc⟩ := emb_rel ψ (ComplexEmbedding.conjugate ψ)
  exact ⟨c, ψ, ⟨ψ, (congrArg InfinitePlace.mk (RingHom.ext h)).trans v.mk_embedding, hc⟩, h, hc⟩
theorem conj_ex' (k : Fld) [NumberField k] (w : RP k) : ∃ (c : Gal k) (φ : Qb →+* ℂ), IsConjAt k w.1 c ∧
    (∀ x : k, φ x = reE w x) ∧ ∀ z, φ ((c : G) z) = starRingEnd ℂ (φ z) := by
  obtain ⟨c, φ, h1, h2, h3⟩ := conj_ex k w.1
  have e : ∀ x : k, φ x = reE w x := fun x => (h2 x).trans (InfinitePlace.embedding_of_isReal_apply w.2 x).symm
  exact ⟨⟨c, mem_Gal.2 fun x hx => φ.injective (by rw [h3, e ⟨x, hx⟩, Complex.conj_ofReal])⟩, φ, h1, e, h3⟩
theorem ker_norm {Γ : Type} [Group Γ] {H N : Subgroup Γ} (χ : H →* ℂˣ) (hχ : ∀ g, χ g = 1 ↔ (g : Γ) ∈ N)
    (le : N ≤ H) : ∀ g ∈ H, ∀ n ∈ N, g * n * g⁻¹ ∈ N := fun g hg n hn =>
  (hχ (⟨g, hg⟩ * ⟨n, le hn⟩ * ⟨g, hg⟩⁻¹)).1 (by
    rw [map_mul, map_mul, (hχ ⟨n, le hn⟩).2 hn, mul_one, ← map_mul, mul_inv_cancel, map_one])
variable (W : WeilGroupTheorems) (B : Bas) (H : LocalLanglandsGL) (A : T.ArtinFiniteOrderGaloisToHeckeCharacter)
include W B H A
end AutomorphicRepresentationsGL
