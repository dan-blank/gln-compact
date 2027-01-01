import ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ArtinMapLemmas
import ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.CyclotomicFields
import ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicCharacters
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Avatar
open Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op.CentralCharacterReciprocity
open ArtinGalois.Z (FiniteAdeles₈ Under auxiliaryObject₂)
open C.Zeta (pl grp)
variable {K : IntermediateField ℚ Qb} [NumberField K] {p : ℕ} [hp : Fact p.Prime]

theorem exists_smul {v v' w} (a : Under K v w) (b : Under K v' w) : ∃ g ∈ K.fixingSubgroup, g • v = v' :=
  (C.Zeta.place_eq_iff_exists_smul (F := K)).1 ((under_iff.1 a).trans (under_iff.1 b).symm)

variable (K) in
theorem of_ae {P : QPlace → Prop} (h : ∀ᶠ v in Z.almostAll, P v) : ∀ᶠ w in cofinite, ∃ v, Under K v w ∧ P v := by
  obtain ⟨n, h⟩ := Z.PartialLFunctionIdentity.ae_iff.1 h
  refine (C.Zeta.ArtinReciprocity.finite_place_image_of_finite_char K ((Set.finite_Iio n).subset (Set.image_preimage_subset QPlace.char _))).eventually_cofinite_notMem.mono fun w k => ?_
  obtain ⟨v, rfl⟩ := C.Zeta.ArtinReciprocity.place_surjective₂ K w
  exact ⟨v, rfl, h v (not_lt.1 fun l => k ⟨v, l, rfl⟩)⟩

theorem exists_aut {k L A : Type} [Field k] [Field L] [Algebra k L] [Normal k L] [Field A] [IsAlgClosed A] (K : IntermediateField k L)
    (j : L →+* A) (σ : K →+* A) (h : j.comp (algebraMap k _) = σ.comp (algebraMap k _)) : ∃ g : L ≃ₐ[k] L, ∀ x, σ x = j (g x) := by
  obtain ⟨f, hf⟩ : ∃ f : L →+* A, ∀ x : K, f x = σ x := let _ := σ.toAlgebra; let f : L →ₐ[K] A := IsAlgClosed.lift; ⟨f, f.commutes⟩
  algebraize [j, j.comp (algebraMap k L)]
  let F : L →ₐ[k] A := ⟨f, fun x => (hf (algebraMap k K x)).trans (congrArg (· x) h).symm⟩
  exact ⟨F.restrictNormal' L, fun x => ((F.restrictNormal_commutes L x).trans (hf x)).symm⟩

theorem exists_galois_extending_embedding {F : PField p} (σ : Emb p F) : ∃ s : PadicAbsoluteGaloisGroup₂ p, σ = s.toAlgHom.comp F.val :=
  (exists_aut F (.id _) σ.toRingHom σ.comp_algebraMap.symm).imp fun _ h => AlgHom.ext h

instance (B : Base p) : Fam.IsIso B := ⟨fun z => (Set.ext_iff.1 B.range_ι z).trans (exists_congr fun _ => eq_comm)⟩

end ArtinSoluble.L.Op.CentralCharacterReciprocity
