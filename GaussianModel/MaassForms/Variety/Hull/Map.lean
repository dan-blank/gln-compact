import GaussianModel.MaassForms.Variety.Hull.Basic

namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k F : SubField Ω} {k' F' : SubField Ω'} {Λ : ℝ}

section
variable {ι : Type} [Finite ι] {N A : Ω.Sub ι}

theorem unnormalisedHull_point_le (x : PPoint F Ω') (le : k ≤ F) (into : ∀ K : Ω.Sub ι, k K → k' (x K)) (n : F N) (a : F A) (l : 0 ≤ Λ) :
    rawHull k' Λ (x N) (x A) ≤ rawHull k Λ N A :=
  le_rawHull fun K m => (rawHull_le l (into K m)).trans (add_le_add (x.exc_value_le₂ n (le m)) (mul_le_mul_of_nonneg_left (x.exc_value_le₂ (le m) a) l))

theorem unnormalisedHull_emb (σ : PartialFieldEmb F Ω') (le : k ≤ F) (onto : ∀ K' : Ω'.Sub ι, k' K' ↔ ∃ K, k K ∧ σ K = K') (n : F N) (a : F A) (Λ : ℝ) :
    rawHull k' Λ (σ N) (σ A) = rawHull k Λ N A :=
  (Function.Surjective.iInf_congr (fun K : {K : Ω.Sub ι // k K} => (⟨σ K.1, (onto _).2 ⟨_, K.2, rfl⟩⟩ : {K : Ω'.Sub ι // k' K}))
    (fun K' => let ⟨K, m, e⟩ := (onto _).1 K'.2; ⟨⟨K, m⟩, Subtype.ext e⟩) fun K => by simp [σ.exc_apply_apply n (le K.2), σ.exc_apply_apply (le K.2) a]).symm

end

namespace Sys
variable {X Y : Sys Ω} (x : PPoint F Ω') (σ : PartialFieldEmb F Ω')

@[simp] protected theorem map_one : (1 : Sys Ω).map x = 1 := by simp [one_def, map_sys x F.top F.bot]

theorem Over.map (h : X.Over k F) (le : k ≤ F) (into : ∀ K : Ω.Sub Unit, k K → k' (σ K)) (into' : ∀ A : Ω.Sub Unit, F A → F' (σ A)) :
    (X.map σ.toPPoint).Over k' F' :=
  over_sys.2 ⟨into _ h.source, into' _ h.kernel, h.pos.trans_eq (σ.exc_apply_apply (le h.source) h.kernel).symm⟩

end Sys
end Maass
