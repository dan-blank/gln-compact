import GaussianModel.Cohomology.Lifting.DeFinetti.SingleOperators
import GaussianModel.Cohomology.Lifting.DeFinetti.Operator

namespace GaussianCohomology
open GaussianFoundations GaussianFoundations.Laurent
open DeFinettiTheory (Tame)
open scoped TensorProduct Kronecker
variable {k R W I : Type} [Field k] [OpField R] [Algebra k R] [Ring W] [Algebra k W]
  {ι κ μ ν σ : I → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)] [∀ i, Fintype (μ i)] [∀ i, Fintype (ν i)] [∀ i, Fintype (σ i)]

theorem exists_ext_of_tame (d : ∀ i, Matrix (ι i) (κ i) (R ⊗[k] W)) (r : I → ℝ)
    (h : ∀ (Λ : NeumannAlg k) (j : R →ₐ[k] Λ), Tame j → ∀ F : Finset I, ∃ (N : NeumannAlg k) (Q : Pairing k Λ W N),
      ∀ i ∈ F, mrank ((d i).map (Q.comap j (.id k W)).both) = r i) :
    ∃ (E : Ext k R) (ρ : W →ₐ[k] E), ∀ i, mrank ((d i).map ((Pairing.sites k E).comap E.emb.alg ρ).both) = r i := by
  choose x c n e using fun i => DeFinettiTheory.exists_operator (d i)
  obtain ⟨E, w, copy, comm, rank⟩ := DeFinettiTheory.exists_ext (k := k) (x := x) (r := fun i => c i * r i) fun F Λ j t =>
    (h Λ j t F).imp fun N => .imp fun Q q i m => (e i N (Q.comap j (.id k W))).trans (congrArg _ (q i m))
  obtain ⟨s⟩ : Nonempty Site := inferInstance
  have odd (b) : RamanujanBound.copyAlong TestsBoundedBy.odd (w s b) = w (TestsBoundedBy.odd s) b := by
    obtain ⟨g, q⟩ := Site.exists_extend (Set.countable_singleton s) TestsBoundedBy.odd.injective.injOn
    rw [RamanujanBound.copyAlong_eq ((lies_iff (Set.countable_singleton s)).2 fun g f => by rw [copy, f s rfl]) q, copy, q s rfl]
  refine ⟨E, w s, fun i => mul_left_cancel₀ (n i) ((e i (.of E) _).symm.trans (.trans ?_
    ((DeFinettiTheory.norm_value_copy ⟨E.emb.alg, w (TestsBoundedBy.odd s), comm _⟩ TestsBoundedBy.even (x i)).trans (rank _ i))))⟩
  refine congrArg norm (congrArg₂ _ (funext fun a => ?_) (funext odd))
  obtain ⟨S, c, l⟩ := exists_lies a
  obtain ⟨g, q⟩ := Site.exists_extend c TestsBoundedBy.even.injective.injOn
  exact (RamanujanBound.copyAlong_eq (E.emb.toOpHom.lies_iff.2 l) q).trans (by simp [RamanujanBound.copyAlong_eq l q])

end GaussianCohomology
