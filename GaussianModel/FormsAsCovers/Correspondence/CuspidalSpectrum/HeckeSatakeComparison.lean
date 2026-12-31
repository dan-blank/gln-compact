import GaussianModel.FormsAsCovers.Correspondence.CuspidalSpectrum.AdelicComparison
import GaussianModel.FormsAsCovers.Correspondence.CuspidalSpectrum.Tamagawa
import GaussianModel.Ramanujan.BaseChange.Whittaker.NormsToLattices

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Close.Spectrum
open NumberField AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Family
open RamanujanBound.Cusp (GA LatAt latFun)
open RamanujanBound.Statement (matrixAt HasSatake maximalCompact)
open RamanujanBound.Lat (std)
open scoped Pointwise

variable {k : Type} [Field k] [NumberField k] {n j : ℕ} {v : Place k} {g : G k n} {φ : G k n → ℂ} {α : Fin n → ℂ}

theorem hasOrder_iff : HasOrder g v j ↔ locPart v g • std _ _ n ∈ subs j (std _ _ n : LatAt n v) := by
  rw [mem_sublattices, SteinbergForms.Analysis.Standard.le_std, RamanujanBound.Lat.level_std, zero_sub]
  refine and_congr (forall₂_congr fun _ _ => Grp.divides_zero) ?_
  obtain ⟨a, e⟩ : ∃ a : ℤ, Valued.v (locPart v g).1.det = WithZero.exp a :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 (locPart v g).det.ne_zero)).symm⟩
  have h := GaussianFoundations.Ideles.one_lt_pnorm' v
  rw [show g.1.det.2 v = (locPart v g).1.det from (compAt v).map_det _, e, WithZero.exp_inj,
    zpow_right_injective₀ (one_pos.trans h) h.ne' ((GaussianFoundations.Ideles.norm_eq_zpow e).symm.trans (RamanujanBound.Change.Whittaker.norm_det _))]

theorem mem_congruence : g ∈ congruence n {v} 0 ↔ g ∈ SubgroupAtPlaces k n {some v} ∧ locPart v g ∈ maximalCompact n v :=
  mem_Cong_single.trans (.and .rfl (hasOrder_iff.trans (mem_sublattices_zero.trans RamanujanBound.Lat.smul_std_eq)))

variable [IsImaginaryQuadratic k]

theorem mem_At (a : GL (Fin n) (v.adicCompletion k)) : toG (matrixAt v a) ∈ SubgroupAtPlaces k n {some v}
  | none, _ => agree_none_iff.2 (by simp [infPart_toG])
  | some w, ne => agree_some_iff.2 (by simp [show w ≠ v by simpa using ne])

theorem toG_locPart (m : g ∈ SubgroupAtPlaces k n {some v}) : toG (matrixAt v (locPart v g)) = g := ext_agree fun w => by
  obtain rfl | ne := eq_or_ne w (some v)
  exacts [agree_some_iff.2 (by simp), (mem_At _ w ne).trans (m w ne).symm]

theorem fixed (u : RamanujanBound.Statement.IsUnramified v fun g => φ (toG g)) : Fixed (congruence n {v} 0) φ := fun a m g => by
  have m := mem_congruence.1 m
  simpa only [map_mul, toG_locPart m.1, toG_ofG] using u _ m.2 (ofG g)

end FormsAsCovers.Close.Spectrum
