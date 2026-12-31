import GaussianModel.Foundations.CompactLieGroups.Basic
import GaussianModel.Foundations.CompactLieGroups.RankOne.CentralExtension
import GaussianModel.Foundations.CompactLieGroups.RankOne.Subgroups
import GaussianModel.Foundations.CompactLieGroups.RankOne.DimensionThree

namespace GaussianFoundations.Lie
open Topology Function Subgroup
open Set hiding center centralizer mem_center_iff
variable {G H : Type} [Group G] [TopologicalSpace G] [T2Space G] [Group H] [TopologicalSpace H] [T2Space H]

theorem isQuaternionic_iff : IsQuaternionic G ↔ ∃ f : S3 →* G, Continuous f ∧ Surjective f := by
  refine ⟨?_, fun ⟨f, c, s⟩ => ?_⟩
  · rintro (h | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
    · exact ⟨1, continuous_const, surjective_to_subsingleton _⟩
    · exact ⟨e.symm.toMonoidHom.comp rot, e.symm.continuous.comp continuous_rot, e.symm.surjective.comp rot_surjective⟩
    · have e := S3.equivSU2.trans e.symm
      exact ⟨e, e.continuous, e.surjective⟩
  by_cases t : f.ker = ⊤
  · exact .inl (subsingleton_of_forall_eq 1 (s.forall.2 fun _ => t.ge trivial))
  have n (q) (h : f q = 1) := S3.normal f.ker t h
  by_cases h : f (-1) = 1
  · exact .inr <| .inl <| equiv_of_same_ker f c s rot continuous_rot rot_surjective fun q => by grind [rot_eq_one]
  · exact .inr <| .inr <| equiv_of_same_ker f c s S3.equivSU2.toMonoidHom S3.equivSU2.continuous S3.equivSU2.surjective fun q =>
      .trans (by grind) S3.equivSU2.toMulEquiv.map_eq_one_iff.symm

theorem IsQuaternionic.bijective (h : IsQuaternionic G) (p : G →* SU2) (c : Continuous p) {g} (n : p g ≠ 1) : Bijective p := by
  obtain ⟨f, k, s⟩ := isQuaternionic_iff.1 h
  obtain ⟨q, rfl⟩ := s g
  have e := S3.equivSU2.symm
  have b : Bijective (p ∘ f) := (e.bijective.of_comp_iff' _).1 <|
    S3.bijective (e.toMonoidHom.comp (p.comp f)) (e.continuous.comp (c.comp k)) fun h => n (by simpa using congr($h q))
  exact ⟨b.1.of_comp_right s, b.2.of_comp⟩

theorem IsQuaternionic.injective (h : IsQuaternionic G) (p : G →* SU2) (c : Continuous p) (s : Surjective p) : Injective p :=
  have ⟨g, e⟩ := s (S3.equivSU2 S3.I)
  (h.bijective p c (g := g) (by simp [e, S3.ext_iff])).1

variable [IsTopologicalGroup G] [CompactSpace G]

variable [IsLie G]

theorem rank_one [ConnectedSpace G] (z : center G = ⊥) (h : ∀ X Y : Alg G, ⁅X, Y⁆ = 0 → X ≠ 0 → ∃ c : ℝ, Y = c • X) :
    Subsingleton G ∨ Nonempty (G ≃ₜ* SpecialOrthogonalThree) := by
  have one {g : G} (h : ∀ X, Commute (Exp X) g) : g = 1 := z.le <| mem_center_iff.2 fun a => mem_centralizer_singleton_iff.1 <|
    (eq_top_of_Exp_mem fun X => mem_centralizer_singleton_iff.2 (h X)).ge trivial
  by_cases! n : ∀ X Y : Alg G, ⁅X, Y⁆ = 0
  · exact .inl (subsingleton_of_forall_eq 1 fun _ => (eq_top_of_Exp_mem (S := ⊥) fun Y => one fun X => commute_Exp (n X Y)).ge trivial)
  obtain ⟨_, _, n⟩ := n
  have b := (stdOrthonormalBasis ℝ (Alg G)).reindex (finCongr (finrank_eq_three h n))
  let T := LinearMap.toMatrixOrthonormal b
  let M : G →* Matrix (Fin 3) (Fin 3) ℝ := T.toMulEquiv.toMonoidHom.comp (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp Ad)
  have e (g i j) : M g i j = inner ℝ (b i) (Ad g (b j)) := LinearMap.toMatrixOrthonormal_apply_apply ..
  have c : Continuous M := continuous_matrix fun i j => by simp only [e]; fun_prop
  have u (g) : M g * star (M g) = 1 := by
    rw [← M.map_one, ← mul_inv_cancel g, M.map_mul]; congr 1; ext i j
    rw [e, ← inner_Ad g, Ad_Ad_inv, real_inner_comm, ← e]; rfl
  have d (g) : (M g).det = 1 := isPreconnected_univ.eq_of_sq_eq c.matrix_det.continuousOn continuousOn_const
    (fun g _ => by simpa [sq, Matrix.star_eq_conjTranspose] using congr($(u g).det)) (fun _ => one_ne_zero) (mem_univ 1) (by simp) (mem_univ g)
  let f : G →* SpecialOrthogonalThree := M.codRestrict _ fun g => ⟨Matrix.mem_unitaryGroup_iff.2 (u g), d g⟩
  have c : Continuous f := c.subtype_mk _
  have i : Injective f := (injective_iff_map_eq_one f).2 fun g h => one fun X => by
    have : Ad g X = X := congr($(T.toMulEquiv.map_eq_one_iff.1 congr($h.1)) X)
    exact eq_mul_inv_iff_mul_eq.1 (by rw [← Exp_Ad, this])
  obtain s | h := SpecialOrthogonalThree.eq_top_or_commute (K := f.range) (isCompact_range c).isClosed (isPreconnected_range c)
  · exact .inr (equiv_of_same_ker (.id G) continuous_id surjective_id f c (f.range_eq_top.1 s) fun g => (map_eq_one_iff f i).symm)
  · exact .inl (subsingleton_of_forall_eq 1 fun g => one fun X => (h _ ⟨_, rfl⟩ _ ⟨_, rfl⟩).of_map i)

theorem isOpen_sup_centralizer {K : Subgroup G} (c : IsClosed (K : Set G)) :
    IsOpen ((K ⊔ centralizer K).subgroupOf (normalizer K) : Set (normalizer (K : Set G))) := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 c.isCompact
  let E := embedded K
  refine isOpen_of_mem_nhds _ (g := 1) ?_
  filter_upwards [E.trace.eventually_inner E.ρ E.cont E.unit (fun z => (K.normalizerMonoidHom z).toMonoidHom)
    (.subtype_mk (f := fun p : normalizer (K : Set G) × K => p.1.1 * p.2.1 * p.1.1⁻¹) (by fun_prop) _) (o := 1) (by simp)] with z ⟨a, h⟩
  refine mem_subgroupOf.2 ((Subgroup.mul_mem_cancel_left _ (mem_sup_left a.2)).1 (mem_sup_right fun x m => ?_))
  have : z.1 * x * z.1⁻¹ = a.1⁻¹ * x * a := congr($(E.inj (h ⟨x, m⟩)).1)
  simpa [mul_assoc] using congr(a.1 * $this.symm * z.1)

end GaussianFoundations.Lie
