import AutomorphicForms.GeneralLinear.Assembly.Towers.Matching
import AutomorphicForms.GeneralLinear.Assembly.Towers.CuspidalSumLemmas
import AutomorphicForms.GeneralLinear.Assembly.Towers.DirichletMeanWeights

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletMeans GeneralLinearForms.Main.Top Pair
variable {K : Type} [Field K] [NumberField K]

theorem isWeaklyAutomorphic_baseChange (D : DegreeOnePlaceRules K) (W : CuspidalSumRules K) (fl : AllRanksTemperedAE K) (b : WeakBaseChange ℚ K) {γ : Sys ℚ} (h : IsWeaklyAutomorphic γ) : IsWeaklyAutomorphic (res K γ) := by
  obtain ⟨S, r, c, hc, e⟩ := h.fam
  have off := D.up _ (ev_notMem S)
  refine (IsWeaklyAutomorphic.sum Finset.univ (fun i => res K (c i)) fun i _ => ?_).congr (off.mono fun w hw => ?_)
  · obtain ⟨⟨f, hf⟩, h1⟩ := hc i
    obtain ⟨Y, hY⟩ := b f ((ev_notMem S).mono fun v hv => ⟨_, hf v hv⟩)
    refine W.ofI fl Y _ ((off.and hY).mono fun w ⟨o, h⟩ => h _ (hf _ o)) ((D.inf.and_eventually off).mono fun w ⟨_, o⟩ z hz => ?_)
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_pow, h1 _ o y hy, one_pow]
  · simp only [Finset.sum_apply, res, e _ hw]
    exact (map_sum (Multiset.mapAddMonoidHom _) _ _).symm

variable [IsGalois ℚ K]

end GeneralLinearForms.LanglandsGroupStatements
