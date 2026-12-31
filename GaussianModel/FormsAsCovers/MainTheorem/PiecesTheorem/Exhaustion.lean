import GaussianModel.Foundations.CompactLieGroups.SubgroupChains
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Smith.BalancedBoxes
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.WholeProfile

noncomputable section

namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Labels Filter Topology Powers Closed MeasureTheory
open Grand (Arith thetaCode HasField Fld)
open Grand.Volume (Exact)
open FormsAsCovers.Close (flow Recurrence)
open GaussianFoundations.Ideles (DegOne)

section
variable {B : Ground} {J : Type} [Countable J] {𝒮 : Ultrafilter J} {A : B.Tame 𝒮} [A.IsNormal] {V : Tuple A} {C : ℝ} {c : B.Cell 𝒮}

theorem Ground.Cell.IsPower.twist (g : B.G) : c.IsPower → (c.twist fun _ => g).IsPower
  | ⟨K, k, 𝒱, π, c₀, e, h⟩ => ⟨K, k, 𝒱, π, c₀.twist fun _ => g, e, fun m => (h m).imp fun _ h a => h (B.conj (fun _ => g) a)⟩

theorem Tuple.Test.val_conj_le (t : V.Test C) (s : B.SplitsAt 𝒮) (pos : 0 ≤ C) {X} (x : V.IsSub X) {γ : J → B.G} (mem : ∀ j, γ j ∈ V.group) :
    t.val c (A.conj γ X) ≤ t.val (c.twist γ) X + 2 * C * V.irr X := by
  obtain ⟨_, x⟩ := x
  obtain ⟨_, a, e, k, -⟩ := x.exists_kernel Set.countable_empty (by simp)
  have := t.val_twist s pos (Ground.Tame.IsNormal.out (A := A)) s 𝒮.map_id c mem k (x' := up (A.conj γ) a) ⟨_, A.conj_ker .. ▸ k.isSubOn.conj mem⟩
  obtain ⟨b, rep⟩ := UltraPower.mk_surjective 𝒮 (A.ι a)
  simp only [← A.conj_ker, e, (Tuple.alike_conj mem _).irr, A.ι_conj, ← rep, Ground.move_mk, Pi.one_apply, B.act_one, id, sub_self, norm_zero] at this
  change t.val c _ ≤ t.val (c.twist γ) _ + _ + _ at this
  linarith

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] [Graph.IsGauss (Fld n)] {Z : GaussianFoundations.Flow}
  {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : DegOne (Fld n) → flow Λ} {L' Ω : Lin} [World L'] [GaussianFoundations.Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω]
  [Products Ω] {R : Realisation (absolute L) L'} {k : SubField Ω} [Exact k] {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} (H : ContainsCurveConstants R k σ) (p : Weight Λ)

namespace Weight

instance (D) : CompactSpace (p.group H D) := isCompact_iff_compactSpace.1 (p.isClosed_group H).isCompact

theorem isAtomless (U) : (H.banded p.zone).IsAtomless U := fun ε pos => by
  obtain ⟨D, le⟩ := p.continuous_lifted.bounded_above_of_compact_support p.zone.profile.3
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt pos (2 * D)
  refine ⟨⟨fun σ => (Weil L).pos σ.1 / δ, ((Weil L).continuous_pos.comp continuous_subtype_val).div_const _⟩, fun g _ σ =>
    congrArg (· / δ) ((show ∀ u, (Weil L).pos (p.zone.π true g * u * (p.zone.π false g)⁻¹) = (Weil L).pos u by simp [p.zone.flat]) σ.1), fun x => ?_⟩
  have meas := (Metric.isClosed_closedBall (x := δ * x) (ε := δ)).measurableSet
  have m := (Weil L).continuous_pos.measurable meas
  have z := (norm_nonneg _).trans (le 1)
  refine ENNReal.toReal_le_of_le_ofReal pos.le ((measure_mono (t := (·.1) ⁻¹' ((Weil L).pos ⁻¹' Metric.closedBall (δ * x) δ)) fun σ (h : |_ / δ - x| ≤ 1) => by
    rwa [div_sub' d.ne', abs_div, abs_of_pos d, div_le_one d] at h).trans ((p.zone.embedding.map_apply p.zone.μ _).ge.trans ?_))
  grw [p.zone.map_μ, withDensity_apply _ m, lintegral_mono fun u => ENNReal.ofReal_le_ofReal (le_of_abs_le (le u) : p.zone.ψ u ≤ D), setLIntegral_const,
    (Weil L).volume_preimage_pos meas, Real.volume_closedBall, ← ENNReal.ofReal_mul z]
  gcongr; linarith

theorem exists_small (abs : LanglandsGroupTheory.IsAbsolute W) {U} (near : U ∈ 𝓝 (1 : p.symmetries)) : ∃ D : LieCover Λ, ↑(p.group H D) ⊆ U := by
  let f (g : p.symmetries) := ((toCover W).hom g.1.1, (toCover W).hom g.1.2)
  have inj (u : (Weil L).ker) (e : (toCover W).hom u = 1) : u = 1 := Subtype.ext <| (absolute L).faithful _ (by simpa using u.2) fun _ _ X m => by
    replace m : W.field X := IsClosure.le abs (absolute L).galExt.isGaloisExt m
    rw [act_toCover _ m, e, W.act.one_apply m]
  obtain ⟨V, v, sub⟩ := mem_prod_self_iff.1 <| nhds_prod_eq (x := (1 : Z)) (y := (1 : Z)) ▸ ((isOpen_interior (s := U)).isClosed_compl.isCompact.image (f := f)
    (by fun_prop)).isClosed.compl_mem_nhds (x := (1, 1)) fun ⟨g, n, e⟩ =>
    n ((Subtype.ext (Prod.ext (inj _ congr($e.1)) (inj _ congr($e.2))) : g = 1) ▸ mem_interior_iff_mem_nhds.2 near)
  obtain ⟨V', w, all⟩ := LieCover.exists_nhds Λ
  obtain ⟨Y, q, lie, small⟩ := Integers.exists_lie_hom (inter_mem v w)
  refine (all q lie (small · · |>.2)).imp fun D e g m => interior_subset (by_contra fun n => ?_)
  have each b : (toCover W).hom (cond b g.1.1 g.1.2).1 ∈ V := let ⟨z, k, one⟩ := (p.mem_group H).1 m b; k ▸ (small _ ((e z).1 one)).1
  exact sub (a := f g) ⟨each true, each false⟩ ⟨g, n, rfl⟩

variable [Wild k] {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {J : Type} [Countable J] {𝒮 : Ultrafilter J} {C : ℝ}
  {A : ((H.banded p.zone).ground count apart).Tame 𝒮} [A.IsNormal]

variable (Fr) in
def Solved (h : Recurrence (Fld n)) {V : Tuple A} (t : V.Test C) (δ : ℝ) (X : A.L.Sub Unit) : Prop := ∀ c c' : Ground.Cell _ 𝒮, c.IsPower → c'.IsPower →
  (∀ (D : LieCover Λ) g, h.Holds (D.q ∘ Fr) g → ∀ (u : ℝ → ℝ) m, letI f σ := u (GaussianFoundations.Flow.pos _ (D.q (p.graph σ))) * g (D.q (p.graph σ))
    integral ((H.banded p.zone).length (c'.slow m)) f = integral ((H.banded p.zone).length (c.slow m)) f) → t.val c' X ≤ t.val c X + C * V.irr X + δ

theorem exhaust (abs : LanglandsGroupTheory.IsAbsolute W) {h : Recurrence (Fld n)} {F : ℕ → LieCover Λ}
    (solutions : ∀ (D : LieCover Λ) f, h.Holds (D.q ∘ Fr) f → ∃ (j : ℕ) (g : _ → ℝ), f ∘ D.q = g ∘ (F j).q) (s : ((H.banded p.zone).ground count apart).SplitsAt 𝒮) (pos : 0 ≤ C)
    {V : ℕ → Tuple A} {E : ∀ j, Frame (V j)} {t : ∀ j, (V j).Test C} {δ} (group : ∀ j, IsClosed (V j).group.carrier ∧ ∀ i, (V j).group ≤ p.group H (F i))
    (solved : ∀ j D Y, (V j).IsSub ((E j).j Y) → A.Fixes (p.group H D ⊓ (V j).group) ((E j).j Y) → p.Solved Fr H h (t j) δ ((E j).j Y)) : Exhaust E t δ := fun U near => by
  obtain ⟨D, small⟩ := p.exists_small H abs near
  refine .of_forall fun j => ⟨p.group H D ⊓ (V j).group, inf_le_right, (p.isClosed_group H).inter (group j).1, fun _ m => small m.1, fun c pow Y sub fixed g m => ?_⟩
  have le := solved j D Y sub fixed c _ pow (pow.twist g) fun D f holds v l => by
    obtain ⟨i, f', e⟩ := solutions D f holds
    simp only [show ∀ z, (flow D.labels).pos (D.q z) = (flow (F i).labels).pos ((F i).q z) from fun z => (D.onto.3 z).trans ((F i).onto.3 z).symm,
      show ∀ z, f (D.q z) = f' ((F i).q z) from congrFun e]
    rw [Banded.integral_twist c tendsto_const_nhds]; simp only [p.graph_smul H ((p.group H (F i)).inv_mem ((group j).2 i m))]
  linarith [(t j).val_conj_le (c := c) s pos sub (γ := fun _ => g) fun _ => m]

end Weight
end FormsAsCovers.Summit.Prime
