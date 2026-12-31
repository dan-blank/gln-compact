import GaussianModel.RankTwo.Multipliers.Jets.Taylor.ExactSections
import GaussianModel.RankTwo.Multipliers.Jets.GenericPoint
import GaussianModel.RankTwo.Multipliers.Jets.BaseChange
import GaussianModel.RankTwo.TameSystems.Norm.OptimalPerturbation
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.FatPointBaseChange
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.FatPointGeneric
import GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.Taylor.TriangleInequality

namespace RankTwoForms.Taylor
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter

variable {K : Ground} {O : Origin₃ K} {s : Multiset Member} {u : ℕ → ℕ} {X : ℕ → Sys (Fun K.k)} {J : Taylor (O.prod s) u X} {F : Sys (Fun K.k)} {β δ ε : ℝ} {B : Ball}
  {T : MovingFatPoint O B u} {M D R G : ℕ → (Fun K.k).Sub Unit}

theorem serves_const₃ (x : T.Serves X) (g : ∀ᶠ n in hyperfilter ℕ, K.S.V.const (G n) ∧ G n ≠ ⊥) : T.Serves fun n => X n * sys (G n) ⊥ := by
  have h := g.and x.rational.over
  refine ⟨(x.rational.of_skew_eq (h.mono fun _ h => h.2.mul (Sys.over_const h.1.1 h.1.2)) (h.mono fun _ h _ _ _ => Norms.skew_mul_const _ K.S.V.rich h.2 h.1.1 h.1.2)).1,
    x.hull.congr' (h.mono fun n h => ?_), x.rank.congr' (h.mono fun n ⟨⟨g, z⟩, o⟩ => ?_)⟩
  · simp only [← mul_assoc]
    rw [Sys.hull_mul_const K.S.V.rich (Sys.source_mem_mul (by simpa using (T.probe n).source_mem) h.2.source) (Sys.over_const h.1.1 h.1.2) (T.probe n).price_pos.le]
  · simp only [MovingFatPoint.jets]
    generalize T.probe n = p
    obtain ⟨N, A, S, s, d, on, oa, e⟩ := (X n).exists_off p.countable
    obtain ⟨σ, og⟩ := exists_on_compl (p.countable.union s) (G n)
    have c := (Sys.over_sys.1 (e ▸ o)).1
    have g' := K.S.V.const.perm_mem σ g
    have op := p.on_part
    rw [Sys.rank_mul, ← e, p.jets_sys c (by sites) (by sites), Sys.rank_sys (G n), ← sys_perm σ (G n), sys_mul on oa (by sites) (by simp), show A ⊔ perm σ ⊥ = A by simp,
      p.jets_sys (Class.inf _ c g') (by sites) (by sites), p.value_const c g' on oa og, ← inf_assoc]
    simp only [Sys.rank_sys]
    rw [inf_comm (p.value N A), Hulls.excess_inf_right_of_le₂ inf_le_right, excess_inf_eq_mul_rk₂ (by sites) (p.on_value on oa) og, ← mul_assoc]
    simp [mul_div_mul_right _ _ (rk_eq_zero.not.2 z)]

end RankTwoForms.Taylor
