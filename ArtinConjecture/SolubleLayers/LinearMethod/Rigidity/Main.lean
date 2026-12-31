import ArtinConjecture.SolubleLayers.LinearMethod.Rigidity.InductiveStep
import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.ZariskiClosure
import ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.LinearAlgebra

namespace ArtinSoluble.L.GaugeRigidity
open Matrix Charts G G.Can

variable {K K' Q Z H H' σ : Type} [Field K] [Field K'] [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z] [Fintype H] [DecidableEq H]
  [Group H] [Fintype H'] [DecidableEq H'] [Group H'] [Fintype σ] {g : Matrix Q Q K} {G : Matrix (Q × H) (Q × H) K}
  {φ : H' →* H} {a : Finset Q → K} {A : Finset (Q × H) → K} {A' : Finset (Q × H') → K} {b : σ → Finset (Q × H) → K}

variable [IsAlgClosed K] [CharZero K] [Uncountable K] [IsAlgClosed K'] [Uncountable K']

theorem Solved.start [Subsingleton H] (eight : 8 ≤ Fintype.card Q) (h2 : (2 : K') ≠ 0) (hg : ∃ g : Matrix Q Q K, pminor g = a)
    (h : ∀ N : Matrix Q Q K', IsSkew id N → Spec a (pminor N)) : Solved a (part (Prod.fst : Q × H → Q) a) := by
  let := uniqueOfSubsingleton (1 : H)
  obtain ⟨U, hU⟩ := exists_univ h2 (c := (id : Q → Q)) (fun _ => rfl) 0
  refine ⟨hg, fun k => funext fun J => congrArg a Finset.image_image, ?_⟩
  rintro g rfl
  have sep {G} : Can.Sep (K := K) (Q := Q) (H := H) G := fun _ _ _ _ _ _ => Subsingleton.elim _ _
  exact ⟨_, (part_pminor_eq_pminor_submatrix Prod.fst_injective g).symm, ⟨fun _ _ => Fintype.sum_unique _, fun _ _ => Fintype.sum_unique _⟩,
    (base_univ hU h2 true).of_spec (by omega) (h _ (hU.skew _)), by simpa [large], fun _ _ _ _ _ _ x hx y => Subsingleton.elim x y ▸ hx, sep, sep,
    fun _ _ _ _ _ _ _ _ _ _ _ => ⟨∅, by simp, fun _ _ x y => by rw [Subsingleton.elim x y]⟩⟩

end ArtinSoluble.L.GaugeRigidity
