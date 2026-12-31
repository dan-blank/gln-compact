import GaussianModel.SteinbergRankThree.Shimura.Points
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations.Ideles
open NumberField Filter Topology Function mixedEmbedding Set Module

variable {K : Type} [Field K] [NumberField K]

instance instDiscreteTopologySubtypeIdeleGroupRingOfIntegersMemSubgroupPrincipalSubgroup : DiscreteTopology (IdeleGroup.principalSubgroup (𝓞 K) K) := by
  refine discreteTopology_of_isOpen_singleton_one (isOpen_singleton_of_finite_mem_nhds _
    (((continuous_sub_right (1 : Adele K)).comp (Units.continuous_val.comp continuous_subtype_val)).tendsto' 1 0 (sub_self _)
      (cube_mem_nhds one_half_pos))
    ((finite_singleton 1).subset ?_))
  rintro ⟨_, a, rfl⟩ (m : algebraMap K (Adele K) a - 1 ∈ cube K (1 / 2))
  obtain rfl : a = 1 := Units.ext (sub_eq_zero.1 (eq_zero_of_mem_cube (r := 1 / 2) (by simpa using m) one_half_lt_one))
  exact Subtype.ext (map_one diag)

theorem exists_idele_path (c : C(ℝ, GaussianFoundations.Ideles.Class K)) (add : ∀ s t, c (s + t) = c s * c t) :
    ∃ x : C(ℝ, Idele K), (∀ s t, x (s + t) = x s * x t) ∧ ∀ s, (x s : GaussianFoundations.Ideles.Class K) = c s := by
  have cover := ((IdeleGroup.principalSubgroup (𝓞 K) K).isQuotientCoveringMap_of_comm
    (isDiscrete_iff_discreteTopology.2 (inferInstanceAs (DiscreteTopology (IdeleGroup.principalSubgroup (𝓞 K) K))))).isCoveringMap
  obtain ⟨x, ⟨one, e⟩, -⟩ := cover.existsUnique_continuousMap_lifts c 0 1 (by simpa [eq_comm] using add 0 0)
  replace e s : (x s : GaussianFoundations.Ideles.Class K) = c s := congrFun e s
  exact ⟨x, fun s => congrFun (cover.eq_of_comp_eq (g₁ := fun t => x (s + t)) (g₂ := fun t => x s * x t) (by fun_prop) (by fun_prop)
    (funext fun t => by simp [e, add]) 0 (by simp [one])), e⟩

theorem Artin.exists_hom {Z : GaussianFoundations.Flow} (A : Artin Z K) : ∃ f : A.group →ₜ* GaussianFoundations.Ideles.Class K, ∀ z, (z.1, f z) ∈ A.rel := by
  choose f rel using fun z : A.group => A.mem_group.1 z.2
  refine ⟨⟨.mk' f fun z w => A.unique (rel _) (mul_mem (rel z) (rel w)), continuous_iff_ultrafilter.2 fun z 𝒰 l => ?_⟩, rel⟩
  have t := (continuous_subtype_val.tendsto z).mono_left l
  obtain ⟨c, -, k⟩ := (Facts.isCompact_preimage_pos (K := K) (isCompact_closedBall (Z.pos z) 1)).ultrafilter_le_nhds' (𝒰.map f) <|
    show ∀ᶠ w in 𝒰, pos (f w) ∈ Metric.closedBall _ _ by
      simpa only [← A.pos_eq (rel _)] using t.eventually (Z.continuous_pos.continuousAt.eventually_mem (Metric.closedBall_mem_nhds _ one_pos))
  rwa [A.unique (A.closed.mem_of_tendsto (t.prodMk_nhds k) (.of_forall rel)) (rel z)] at k

namespace Weil
variable [Datum] {Z : GaussianFoundations.Flow} (W : Weil Z)

omit [Datum] in
theorem real_mem_group (i : K →+* GaussianFoundations.Motives.Qbar) (s) : Z.real s ∈ (W.artin i).group :=
  have o := (W.artin i).isOpen_group
  Set.eq_univ_iff_forall.1 ((IsClopen.preimage ⟨Subgroup.isClosed_of_isOpen _ o, o⟩ Z.continuous_real).eq_univ ⟨0, by simp⟩) s

theorem exists_flow : ∃ a : ℝ → Scalˣ, Continuous a ∧ (∀ s t, a (s + t) = a s * a t) ∧ ∀ s, (Z.real s, central (a s)) ∈ W.pairs := by
  obtain ⟨f, rel⟩ := (W.artin embE).exists_hom
  obtain ⟨x, add, e⟩ := exists_idele_path ⟨fun s => f ⟨_, W.real_mem_group embE s⟩, (map_continuous f).comp (Z.continuous_real.subtype_mk _)⟩
    fun s t => (congrArg f (Subtype.ext (Z.real_add s t))).trans (map_mul f ⟨_, W.real_mem_group embE s⟩ ⟨_, W.real_mem_group embE t⟩)
  refine ⟨fun s => Units.map (Away.proj lam).toMonoidHom (x (s / 3)), (Away.continuous_proj.units_map _).comp (by fun_prop),
    by simp [add_div, add], fun s => W.mem_pairs.2 ⟨x s, e s ▸ rel ⟨_, W.real_mem_group embE s⟩, ?_⟩⟩
  conv_lhs => rw [← add_thirds s, add, add]
  simp [pow_three']

def Fr (s : ℝ) : W.pairs := ⟨_, W.exists_flow.choose_spec.2.2 s⟩

@[simp] theorem Fr_fst (s) : (W.Fr s).1.1 = Z.real s := rfl

@[fun_prop] theorem continuous_Fr : Continuous W.Fr :=
  (Z.continuous_real.prodMk (continuous_central.comp W.exists_flow.choose_spec.1)).subtype_mk _

end Weil
end SteinbergRankThree
