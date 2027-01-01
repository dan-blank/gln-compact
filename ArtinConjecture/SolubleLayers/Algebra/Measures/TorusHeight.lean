import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.GeneralPosition
namespace ArtinSoluble.Transversal
open Iwasawa
variable {p : ℕ} [Fact p.Prime] (k : Type) [Field k] [CharP k p] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]

include p in
theorem of_eq_one {a : G} (h : of k a = 1) : a = 1 := by
  by_contra ha
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := a)) (Ne.symm ha)
  have := congrArg (proj U.toOpenSubgroup) h
  rw [proj_of, map_one, MonoidAlgebra.one_def] at this
  exact hU ((QuotientGroup.eq_one_iff a).1 (MonoidAlgebra.single_left_injective one_ne_zero this)) rfl

section
variable {m : ℕ} (e : G ≃ₜ* Multiplicative (Fin m → ℤ_[p]))

noncomputable def subtorusIdeal (N : Submodule ℤ_[p] (Fin m → ℤ_[p])) : Ideal (Iwasawa k G) := augIdeal k {g | (e g).toAdd ∈ sat N}

theorem subtorusIdeal_isPrime_and_mem_sat (N : Submodule ℤ_[p] (Fin m → ℤ_[p])) : (subtorusIdeal k e N).IsPrime ∧ ∀ g, of k g - 1 ∈ subtorusIdeal k e N → (e g).toAdd ∈ sat N := by
  obtain ⟨r, ℓ, hℓ⟩ : ∃ (r : ℕ) (ℓ : (Fin m → ℤ_[p]) →ₗ[ℤ_[p]] Fin r → ℤ_[p]), ∀ a, ℓ a = 0 ↔ a ∈ sat N := by
    let T := Submodule.torsion ℤ_[p] ((Fin m → ℤ_[p]) ⧸ N)
    refine ⟨_, (Module.finBasis ℤ_[p] (_ ⧸ T)).equivFun.toLinearMap ∘ₗ T.mkQ ∘ₗ N.mkQ, fun a => ?_⟩
    exact (Module.finBasis ℤ_[p] (_ ⧸ T)).equivFun.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero T)
  let φ : G →ₜ* Multiplicative (Fin r → ℤ_[p]) :=
    ⟨.mk' (fun g => .ofAdd (ℓ (e g).toAdd)) (by simp), ℓ.continuous_on_pi.comp e.continuous⟩
  have h : subtorusIdeal k e N = RingHom.ker (push k φ) := by
    rw [ker_push, subtorusIdeal]; exact congrArg (augIdeal k) (Set.ext fun g => (hℓ (e g).toAdd).symm)
  rw [h]
  exact ⟨RingHom.ker_isPrime _, fun g hg => (hℓ _).1 (of_eq_one k (a := φ g) (by simpa [sub_eq_zero] using hg))⟩

theorem le_height_ideal_of_linearIndependent {n : ℕ} (v : Fin n → Fin m → ℤ_[p]) (hv : LinearIndependent ℤ_[p] v) :
    n ≤ (subtorusIdeal k e (Submodule.span _ (Set.range v))).height := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := fun N => (subtorusIdeal_isPrime_and_mem_sat k e N).1
    have hle : Submodule.span ℤ_[p] (Set.range (v ∘ Fin.succ)) ≤ Submodule.span _ (Set.range v) :=
      Submodule.span_mono (Set.range_comp_subset_range _ _)
    have hlt : subtorusIdeal k e (Submodule.span _ (Set.range (v ∘ Fin.succ))) < subtorusIdeal k e (Submodule.span _ (Set.range v)) := by
      refine lt_of_le_not_ge (Ideal.span_mono (Set.image_mono fun g hg => mem_sat.2 ((mem_sat.1 hg).imp fun _ h => ⟨h.1, hle h.2⟩))) fun h => ?_
      have := (subtorusIdeal_isPrime_and_mem_sat k e _).2 (e.symm (.ofAdd (v 0))) (h (Ideal.subset_span ⟨_, le_sat _ (Submodule.subset_span (by simp)), rfl⟩))
      obtain ⟨r, hr, h⟩ := mem_sat.1 this
      rw [e.apply_symm_apply] at h
      refine hr (hv.eq_zero_of_smul_mem_span 0 r (Submodule.span_mono ?_ h))
      rintro _ ⟨i, rfl⟩; exact ⟨i.succ, by simp, rfl⟩
    refine le_trans ?_ (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
    push_cast; gcongr; exact ih _ (hv.comp _ (Fin.succ_injective _))
end

end ArtinSoluble.Transversal
