import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.CoverIsomorphism
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Statement
namespace ArtinSoluble.C.Rec
theorem exists_minors (R κ ν : Type) [CommRing R] [Fintype κ] [DecidableEq κ] [Fintype ν] : ∃ (n : ℕ) (l : Fin n → κ → ν),
    ∀ {V N : Type} [AddCommGroup V] [Module R V] [AddCommGroup N] [Module R N] (Y : V [⋀^κ]→ₗ[R] N) (e : ν → V) (x : κ → ν → R),
      ∑ s, (Matrix.of fun i j => x i (l s j)).det • Y (fun j => e (l s j)) = Y fun i => ∑ t, x i t • e t := by
  classical
  obtain ⟨n, ⟨q⟩⟩ := Finite.exists_equiv_fin (Set.range (Set.range : (κ → ν) → Set ν) ∩ {S | S.ncard = Nat.card κ} : Set (Set ν))
  choose l hl using fun s => (q.symm s).2.1
  refine ⟨n, l, fun {V N} _ _ _ _ Y e x => ?_⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : (ν → R) [⋀^κ]→ₗ[R] N, ∀ x, Z x = ∑ s, (Matrix.of fun i j => x i (l s j)).det • Y (fun j => e (l s j)) :=
    ⟨∑ s, (Matrix.detRowAlternating.compLinearMap (LinearMap.funLeft R R (l s))).smulRight (Y fun j => e (l s j)),
      fun x => map_sum (AddMonoidHom.mk' (fun Z : (ν → R) [⋀^κ]→ₗ[R] N => Z x) fun _ _ => rfl) _ _⟩
  suffices Z = Y.compLinearMap (Fintype.linearCombination R e) by rw [← hZ, this]; rfl
  refine (Pi.basisFun R ν).ext_alternating fun v hv => ?_
  obtain ⟨s, hs⟩ := q.symm.surjective ⟨_, ⟨v, rfl⟩, Set.ncard_range_of_injective hv⟩
  have perm (t) (h : Set.range v ⊆ Set.range (l t)) : ∃ σ : Equiv.Perm κ, v = l t ∘ σ := by
    obtain ⟨σ, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 h
    exact ⟨.ofBijective σ (Finite.injective_iff_bijective.1 hv.of_comp), rfl⟩
  rw [hZ, Fintype.sum_eq_single s fun t ne => ?_]
  · obtain ⟨σ, rfl⟩ := perm s (by rw [hl, hs])
    rw [show (Matrix.of fun i j => Pi.basisFun R ν ((l s ∘ σ) i) (l s j)) = (1 : Matrix κ κ R).submatrix σ id by
      ext; simp [Pi.single_apply, Matrix.one_apply, ((σ.injective_comp _).1 hv).eq_iff, eq_comm], Matrix.det_permute]
    simpa [Int.cast_smul_eq_zsmul, Units.smul_def, Function.comp_def] using (Y.map_perm (fun j => e (l s j)) σ).symm
  obtain ⟨_, ⟨i, rfl⟩, h⟩ := Set.not_subset.1 fun h => (perm t h).elim fun σ e => ne (q.symm.injective (Subtype.ext (by rw [hs, ← hl]; simp [e])))
  rw [Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [show l t j ≠ v i from fun e => h ⟨j, e⟩], zero_smul]

end ArtinSoluble.C.Rec
