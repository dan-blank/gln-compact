import GaussianModel.FormsAsCovers.RankModules.Defs
import GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.HallQuiver

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub
open FormsAsCovers.Tuples.Stable (box)
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {k N : Lin} [Tensor k] [Complete k] [Products k] [Sited N] {ι : Type}

def irregularity {N : Lin} [Ranked N] (d : Op N) (A B : N.Sub Unit) : ℝ := rk B - rk A - 2 * exc (img d B) A

structure Relates {N : Lin} [Ranked N] (a : ι → Op N) (η : ℝ) {n : ℕ} (X X' : ℕ → N.Sub Unit) (R : N.Sub (Fin n ⊕ Fin n)) : Prop where
  low : (box fun l : Fin n => X l).prod (box fun l : Fin n => X' l) ≤ R
  high : R ≤ (box fun l : Fin n => X (l + 1)).prod (box fun l : Fin n => X' (l + 1))
  total : exc (box fun l : Fin n => X (l + 1)) (R.map .fst) ≤ η
  onto : exc (box fun l : Fin n => X' (l + 1)) (R.map .snd) ≤ η
  injective : exc (R.comap .inl) (box fun l : Fin n => X l) ≤ η
  single : exc (R.comap .inr) (box fun l : Fin n => X' l) ≤ η
  commutes (i) : ∃ R', exc R R' ≤ η ∧ ∀ v ∈ R', (fun x => a i (v x)) ∈ R

namespace Kron
variable (M : Kron k ι) (j : SitedFieldEmbedding k N)

def growth (X : N.Sub Unit) : ℝ := rk (img (M.q.map j.toHom) X) - M.l * rk (img (M.p.map j.toHom) X)

def IsWild (X : N.Sub Unit) : Prop := ∃ T : Set Site, T.Countable ∧ Disjoint (M.sites ∪ M.spare) T ∧ On (M.sites ∪ T) X ∧
  ∀ a ∈ off M.ring T, Keeps (a.map j.toHom) X

def IsPiece (X Z Z' : N.Sub Unit) : Prop := Z ≤ Z' ∧ ∃ S, M.sites ∪ M.spare ⊆ S ∧ On S X ∧ On Sᶜ Z ∧ On Sᶜ Z'

end Kron
end FormsAsCovers.Labels
