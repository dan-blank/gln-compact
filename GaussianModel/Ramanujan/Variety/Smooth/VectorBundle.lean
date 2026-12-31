import GaussianModel.Ramanujan.Variety.Smooth.Bundles.LocalBases

noncomputable section
namespace RamanujanBound.Variety
open TensorProduct CategoryTheory
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {S : Set X.Point} {M N P : Type}
  [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] [AddCommGroup P] [Module X.A P] {f : M →ₗ[X.A] N} {g : N →ₗ[X.A] P}

theorem bundle_of_flat [Module.Finite X.A M] [Module.Flat X.A M] : X.Bundle M := ⟨‹_›, flatOn_of_flat⟩

namespace Bundle

theorem of_equiv (h : X.Bundle M) (e : M ≃ₗ[X.A] N) : X.Bundle N := have := h.finite; ⟨.equiv e, h.flat.of_equiv e⟩
theorem prod (h : X.Bundle M) (h' : X.Bundle N) : X.Bundle (M × N) := have := h.finite; have := h'.finite; ⟨inferInstance, h.flat.prod h'.flat⟩

theorem tensor (h : X.Bundle M) (h' : X.Bundle N) : X.Bundle (M ⊗[X.A] N) :=
  have := h.finite; have := h'.finite; ⟨inferInstance, h.flat.tensor h'.flat⟩

theorem pi {ι : Type} [Finite ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module X.A (M i)] (h : ∀ i, X.Bundle (M i)) :
    X.Bundle (∀ i, M i) := have := fun i => (h i).finite; ⟨inferInstance, .pi fun i => (h i).flat⟩

theorem pull {M : X.Mod} (h : X.Bundle M) (f : Map Y X) : Y.Bundle (f.pull M) := have := h.finite; ⟨inferInstance, h.flat.pull f⟩

variable [IsNoetherianRing X.A]

theorem ker (hN : X.Bundle N) (hP : X.Bundle P) (s : X.SurjOn .univ g) : X.Bundle g.ker := have := hN.finite; ⟨inferInstance, hN.flat.ker hP.flat s⟩
theorem hom (h : X.Bundle M) (h' : X.Bundle N) : X.Bundle (M →ₗ[X.A] N) :=
  have := h.finite; have := h'.finite; have := Module.finitePresentation_of_finite X.A M; ⟨inferInstance, h.flat.hom h'.flat⟩

theorem dual (h : X.Bundle M) : X.Bundle (M →ₗ[X.A] X.A) := h.hom bundle_of_flat

end Bundle

variable [IsNoetherianRing X.A]

theorem FlatOn.exists_frame {M : X.Mod} [Module.Finite X.A M] (h : X.FlatOn S M) {x : X.Point} (hx : x ∈ S) :
    ∃ s : X.Form, s.val ∉ x.ideal ∧ Nonempty (M.Frame s (Fin (x.freeRank M))) := by
  obtain ⟨d, v, hv, i⟩ := h.exists_basis hx
  exact (i.exists_frame hv).imp fun _ e => ⟨e.1, e.2.nonempty⟩

theorem isOpen_flat [Module.Finite X.A M] : IsOpen {x : X.Point | Module.Flat x.Ring (x.Stalk M)} := by
  have := Module.finitePresentation_of_finite X.A M
  convert (Module.isOpen_freeLocus (M := M)).preimage (continuous_toSpec (X := X))
  exact Set.ext fun x => ⟨fun (_ : Module.Flat ..) => Module.free_of_flat_of_isLocalRing (R := x.Ring) (P := x.Stalk M),
    fun (_ : Module.Free x.Ring (x.Stalk M)) => Module.Flat.of_free⟩

theorem FlatOn.isoOn_eval [Module.Finite X.A M] (h : X.FlatOn S M) : X.IsoOn S (Module.Dual.eval X.A M) := fun x hx => by
  have := Module.finitePresentation_of_finite X.A M
  obtain ⟨t, ht, n, v, c, e⟩ := (h.flatAt hx).exists_dual
  refine ⟨x.injective_iff.2 fun m z => ⟨t, ht, ?_⟩, x.surjective_iff.2 fun w => ⟨t, ht, ∑ i, w (c i) • v i, LinearMap.ext fun u => ?_⟩⟩
  · simp [← e, show ∀ i, c i m = 0 from fun i => congr($z (c i))]
  · have : ∑ i, u (v i) • c i = t • u := LinearMap.ext fun m => by simpa [mul_comm] using congr(u $(e m))
    simpa [mul_comm] using congr(w $this)

theorem FlatOn.isoOn_dualTensorHom [Module.Finite X.A M] (h : X.FlatOn S M) : 
    X.IsoOn (M := Module.Dual X.A M ⊗[X.A] N) S (dualTensorHom X.A M N) := fun x hx => by
  have := Module.finitePresentation_of_finite X.A M
  obtain ⟨t, ht, n, v, c, e⟩ := (h.flatAt hx).exists_dual
  refine ⟨x.injective_iff.2 fun w z => ⟨t, ht, ?_⟩,
    x.surjective_iff.2 fun u => ⟨t, ht, ∑ i, c i ⊗ₜ u (v i), LinearMap.ext fun m => by simpa using congr(u $(e m))⟩⟩
  suffices t • w = ∑ i, c i ⊗ₜ dualTensorHom X.A M N w (v i) by simpa [z]
  clear z
  induction w using TensorProduct.inductionOn with
  | add _ _ p q => simp [p, q, tmul_add, Finset.sum_add_distrib]
  | tmul u y => ?_
  have : ∑ i, u (v i) • c i = t • u := LinearMap.ext fun m => by simpa [mul_comm] using congr(u $(e m))
  simp only [smul_tmul', ← this, sum_tmul, dualTensorHom_apply, ← smul_tmul]

theorem Mod.exists_embedding (M : X.Mod) [Module.Finite X.A M] :
    ∃ (n : ℕ) (d : Fin n → X.G) (u : M ⟶ X.free d), ∀ S, X.FlatOn S M → X.InjOn S u.hom ∧ X.FlatOn S (Mod.coker u) := by
  have := Module.finitePresentation_of_finite X.A M
  obtain ⟨n, d, w, hw, top⟩ := (M.ihom X.O).exists_generators (S := ⊤) Module.Finite.fg_top
  refine ⟨n, d, ⟨(Finsupp.linearEquivFunOnFinite X.A X.A _).symm.1 ∘ₗ .pi w, fun h => (Submodule.mem_iInf _).2 fun i => hw i _ _ h⟩,
    fun S h => flatOn_of_flat.of_retraction fun x hx => ?_⟩
  obtain ⟨t, ht, m, v, c, e⟩ := (h.flatAt hx).exists_dual
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun X.A).1 (top.ge (Submodule.mem_top (x := c i)))
  exact ⟨t, ht, ∑ i, (∑ j, a i j • Finsupp.lapply (R := X.A) (M := X.A) j).smulRight (v i), fun m => by simp [← e, ← ha]⟩

end RamanujanBound.Variety
