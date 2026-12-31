import GaussianModel.SteinbergRankThree.Generation.Modules.Subquotients
noncomputable section
namespace SteinbergRankThree.CoordinateGeneration.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable {N : Lin} [Sited N] {U κ : Type} [Fintype U] [Finite κ] {R S S' : Set Site} {c : ℝ}

def directSumSub₃ (A : U → N.Sub Unit) : N.Sub U := inter fun u => (A u).comap (.pull fun _ => u)

omit [Sited N] in
@[simp] theorem mem_directSumSub₃ {A : U → N.Sub Unit} {x} : x ∈ directSumSub₃ A ↔ ∀ u, (fun _ => x u) ∈ A u := by simp [directSumSub₃]

theorem avoids_of_prod {ι : Type} [Finite ι] {u} {X : N.Sub ι} {Y : N.Sub κ} (h : Sites.Avoids u (X.prod Y)) : Sites.Avoids u X ∧ Sites.Avoids u Y :=
  ⟨map_fst_prod X Y ▸ Class.map _ h, map_snd_prod X Y ▸ Class.map _ h⟩

section
variable {𝒜 ℬ : Class N} (ha : IsFree 𝒜) (hb : IsFree ℬ) {T T' X X' Q : N.Sub Unit}
include ha hb

theorem exc_inf_pow_eq_mul {K K'} {Y Y' : N.Sub κ} (a : 𝒜 T) (a' : 𝒜 K) (b : ℬ T') (b' : ℬ K') (i : Indep (T.prod K) (T'.prod K'))
    (j : Indep ((T.prod K).prod (T'.prod K')) (Y.prod Y')) :
    exc ((T ⊓ T').pow κ ⊓ Y) ((K ⊔ K').pow κ ⊔ Y') = exc T K * exc T' K' * exc Y Y' := by
  rw [Lin.Sub.pow_inf, Lin.Sub.pow_sup, inf_assoc, sup_assoc, ha.excess_mul_right_of_indep a a' (by sites using [→ avoids_of_prod]),
    hb.excess_mul_right_of_indep b b' (by sites using [→ avoids_of_prod]), mul_assoc]

end
end SteinbergRankThree.CoordinateGeneration.Modules
