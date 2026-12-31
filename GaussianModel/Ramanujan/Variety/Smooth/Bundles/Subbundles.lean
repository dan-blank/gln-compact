import GaussianModel.Ramanujan.Variety.Smooth.VectorBundle

noncomputable section
namespace RamanujanBound.Variety
open TensorProduct Module
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {S T : Set X.Point} {x y : X.Point} {M N P Q : Type}
  [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] [AddCommGroup P] [Module X.A P] [AddCommGroup Q] [Module X.A Q]
  {f : M →ₗ[X.A] N} {g : N →ₗ[X.A] P}

variable [IsNoetherianRing X.A] [Module.Finite X.A M] [Module.Finite X.A N] [Module.Finite X.A P]

variable (x M Q) in
theorem Point.isoOn_stalkMap : X.IsoOn {x} (LocalizedModule.map x.ideal.primeCompl (M := M) (N := Q)) :=
  have := finitePresentation_of_finite X.A M
  .mk (injOn_point.2 fun _ z => ((IsLocalizedModule.eq_zero_iff x.ideal.primeCompl _).1 z).elim fun s e => ⟨s, s.2, e⟩) <| surjOn_point.2 fun u =>
    (IsLocalizedModule.surj x.ideal.primeCompl (LocalizedModule.map _) u).elim fun p e => ⟨p.2, p.2.2, p.1, e.symm⟩

omit [IsNoetherianRing X.A] [Module.Finite X.A M] [Module.Finite X.A N] in
private theorem square : (x.stalkMap f).lcomp X.A (x.Stalk Q) ∘ₗ LocalizedModule.map _ = LocalizedModule.map _ ∘ₗ f.lcomp X.A Q :=
  LinearMap.ext fun u => (x.stalkMap_comp f u).symm

section
variable (Q)

theorem SurjOn.lcomp (s : X.SurjOn S f) : X.InjOn S (f.lcomp X.A Q) := fun x hx =>
  (injOn_congr (x.isoOn_stalkMap N Q) (x.isoOn_stalkMap M Q).inj square).2 (.of_injective (s x hx).injective_linearMapComp_right) x rfl

theorem IsoOn.lcomp (s : X.IsoOn S f) : X.IsoOn S (f.lcomp X.A Q) := .mk (s.surj.lcomp Q) fun x hx =>
  (surjOn_congr (x.isoOn_stalkMap N Q).surj (x.isoOn_stalkMap M Q) square).2
    (.of_surjective ((s.stalkEquiv hx).symm.congrLeft (x.Stalk Q) X.A).surjective) x rfl

theorem ExactOn.lcomp (e : X.ExactOn S f g) (s : X.SurjOn S g) : X.ExactOn S (g.lcomp X.A Q) (f.lcomp X.A Q) := fun x hx =>
  (exactOn_congr (x.isoOn_stalkMap P Q).surj (x.isoOn_stalkMap N Q) (x.isoOn_stalkMap M Q).inj square square).2
    (.of_exact (LinearMap.exact_lcomp_of_exact_of_surjective (x.Stalk Q) (e x hx) (s x hx))) x rfl

theorem FlatOn.surjOn_lcomp (h : X.FlatOn S P) (i : X.InjOn S f) (e : X.ExactOn S f g) (s : X.SurjOn S g) : X.SurjOn S (f.lcomp X.A Q) := fun x hx => by
  have := h.free hx
  obtain ⟨r, p⟩ := (((e x hx).split_tfae (i x hx) (s x hx)).out 1 2).1 (projective_lifting_property _ _ (s x hx))
  exact (surjOn_congr (x.isoOn_stalkMap N Q).surj (x.isoOn_stalkMap M Q) square).2 (.of_surjective fun u => ⟨u ∘ₗ r, congr(u ∘ₗ $p)⟩) x rfl

end

end RamanujanBound.Variety
