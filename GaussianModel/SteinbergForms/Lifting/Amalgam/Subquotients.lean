import GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.AbelianModel.Subquotients
import GaussianModel.SteinbergRankThree.LineBundles.WildField.ExactClasses
import GaussianModel.Ramanujan.Field.Brackets.LinearAlgebraOfObject
import Mathlib.CategoryTheory.Center.Linear

noncomputable section

namespace SteinbergForms.Lifting.Amalgam
open CategoryTheory Limits RamanujanBound GaussianFoundations SteinbergRankThree.Picard.Slices.Subquot
open GaussianFoundations.Laurent (Op)
open SteinbergRankThree.Bundles.DeFinettiTheory (toMap)

variable {N : Lin} [Ranked N] {E F : Obj N}

theorem rk_ker_add_range (f : E ⟶ F) : rk (ker f) + rk (range f) = rk E.top + rk F.bot := by
  have a := rk_exact .fst f.graph
  have b := rk_exact .snd f.graph
  have e : f.graph.map .fst = E.top := Lin.Sub.ext fun _ => Lin.Sub.mem_map_fst.trans ⟨fun ⟨_, h⟩ => (f.mem h).1, f.total⟩
  have s (x : E.shape.I ⊕ F.shape.I → N.M) : ∃ u v, x = Sum.elim u v := ⟨_, _, (Sum.elim_comp_inl_inr x).symm⟩
  have u : f.graph ⊓ .ker .fst = F.bot.map .inr := Lin.Sub.ext fun x => by
    obtain ⟨u, v, rfl⟩ := s x
    have := f.null (y := v) (zero_mem _)
    simp [Sum.elim_eq_iff, Lin.Sub.Rel] at this ⊢; grind
  have v : f.graph ⊓ .ker .snd = (ker f).map .inl := Lin.Sub.ext fun x => by
    obtain ⟨u, v, rfl⟩ := s x
    simp [Sum.elim_eq_iff, mem_ker, Lin.Sub.Rel]; grind
  rw [e, u, rk_map_eq (by simp [funext_iff])] at a
  rw [v, rk_map_eq (f := .inl) (by simp [funext_iff])] at b
  rw [range]; linarith

instance instLengthObj_gaussianModel : Length (Obj N) where
  len E := rk E.top - rk E.bot
  len_nonneg E := sub_nonneg.2 (rk_mono E.le)
  len_add S s := by
    have a := rk_ker_add_range S.f
    have b := rk_ker_add_range S.g
    obtain ⟨_, k, -, e⟩ := exists_sub_of_le (le_ker S.g) (ker_le _)
    obtain ⟨_, q, -, d⟩ := exists_quot_of_le (le_range S.f) (range_le _)
    have := comp_eq_zero.1 (s.exact.comp_eq_zero (comp_eq_zero.2 e.le) (comp_eq_zero.2 d.ge))
    rw [(mono_iff.1 s.mono_f).antisymm (le_ker _), (comp_eq_zero.1 S.zero).antisymm (by rwa [e, d] at this)] at a
    rw [← (epi_iff.1 s.epi_g).antisymm (range_le _)] at b
    linarith
  isZero_of_len {E} h := (IsZero.iff_id_eq_zero _).2 (eq_zero_iff.2 ((range_le _).trans (eq_of_le_of_rk_le E.le (sub_eq_zero.1 h).le).ge))

theorem len_eq (E : Obj N) : len E = rk E.top - rk E.bot := rfl

theorem rank_eq (f : E ⟶ F) : rank f = rk (range f) - rk F.bot := by
  obtain ⟨X, k, i, e⟩ := exists_sub_of_le (le_range f) (range_le _)
  obtain ⟨u, h⟩ := exists_lift i e.ge
  have := mono_iff.2 i
  have : Epi u := epi_iff.2 fun x m => by
    obtain ⟨y, a⟩ := k.total m
    obtain ⟨z, b⟩ := mem_range.1 (e ▸ mem_range.2 ⟨x, a⟩)
    obtain ⟨w, c, d⟩ := Lin.Sub.rel_relComp.1 (show (u ≫ k).graph.Rel z y from h ▸ b)
    exact mem_range.2 ⟨z, (u.congr c).2 (i (mem_ker.2 (by simpa using d.sub a)))⟩
  have := rk_ker_add_range k
  rw [e, i.antisymm (le_ker _)] at this
  rw [rank_eq_len u k h, len_eq]; linarith

end SteinbergForms.Lifting.Amalgam
