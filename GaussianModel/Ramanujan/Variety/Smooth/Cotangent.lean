import GaussianModel.Ramanujan.Variety.Smooth.FlatOn
import GaussianModel.Ramanujan.Variety.Smooth.LaurentChart
import GaussianModel.Ramanujan.Variety.GradedModule.Basic
import GaussianModel.Ramanujan.Variety.GradedModule.GradedPieces

noncomputable section
namespace RamanujanBound.Variety
open KaehlerDifferential CategoryTheory
variable {k : Type} [CommRing k] (X : Variety k)

theorem exists_derivation_of_forms {N : Type} [AddCommGroup N] [Module X.A N] [Module k N] [IsScalarTower k X.A N] (u : X.G → X.A →ₗ[k] N)
    (H : ∀ g h, ∀ a ∈ X.deg g, ∀ b ∈ X.deg h, u (g + h) (a * b) = a • u h b + b • u g a) :
    ∃ δ : Derivation k X.A N, ∀ g, ∀ a ∈ X.deg g, δ a = u g a := by
  let v := DirectSum.toModule k _ N (fun g => u g ∘ₗ (X.deg g).subtype) ∘ₗ (DirectSum.decomposeLinearEquiv X.deg).toLinearMap
  have e (g a) (h : a ∈ X.deg g) : v a = u g a :=
    (congrArg (DirectSum.toModule k _ N _) (DirectSum.decompose_of_mem X.deg h)).trans (DirectSum.toModule_lof ..)
  refine ⟨.mk' v fun a b => ?_, e⟩
  refine X.O.induction (fun g a ha => ?_) (fun a c ha hc => by simp only [add_mul, map_add, ha, hc]; module) a
  refine X.O.induction (fun h b hb => ?_) (fun b c hb hc => by simp only [mul_add, map_add, hb, hc]; module) b
  rw [e _ _ ha, e _ _ hb, e _ _ (X.mul_mem ha hb rfl), H g h a ha b hb]

def differentialDeg (l : X.G) : Submodule k Ω[X.A⁄k] := .span k {w | ∃ g h, ∃ a ∈ X.deg g, ∃ b ∈ X.deg h, g + h = l ∧ a • D k X.A b = w}

private def copies : X.Parts fun _ => Ω[X.A⁄k] where
  act _ := (Algebra.lsmul k k Ω[X.A⁄k] (A := X.A)).toLinearMap ∘ₗ Submodule.subtype _
  one_act v := one_smul X.A v
  mul_act _ _ a b v := mul_smul a.1 b.1 v

theorem isInternal_differentialDeg : DirectSum.IsInternal X.differentialDeg := by
  have act {g h l a} (ha : a ∈ X.deg g) (e : g + h = l) (w) : a • X.copies.of h w = X.copies.of l (a • w) := X.copies.smul_of e ha w
  obtain ⟨δ, hδ⟩ := X.exists_derivation_of_forms (fun g => X.copies.of g ∘ₗ (D k X.A).toLinearMap) fun g h a ha b hb => by
    simp [act ha rfl, act hb (add_comm h g)]
  refine isInternal_of_proj (top_unique fun w _ => ?_) fun l =>
    ⟨(X.copies.component l).toAddMonoidHom.comp δ.liftKaehlerDifferential.toAddMonoidHom, fun n w m => ?_⟩
  · obtain ⟨c, rfl⟩ := KaehlerDifferential.linearCombination_surjective k X.A w
    refine Submodule.finsuppSum_mem _ _ _ _ fun b _ => ?_
    refine X.O.induction (P := fun a : X.A => a • D k X.A b ∈ _) (fun g a ha => ?_) (fun _ _ a b => by rw [add_smul]; exact add_mem a b) (c b)
    refine X.O.induction (fun h b hb => ?_) (fun _ _ a b => by rw [map_add, smul_add]; exact add_mem a b) b
    exact Submodule.mem_iSup_of_mem (g + h) (Submodule.subset_span ⟨g, h, a, ha, b, hb, rfl, rfl⟩)
  · have : δ.liftKaehlerDifferential w = X.copies.of n w := LinearMap.eqOn_span (f := δ.liftKaehlerDifferential.restrictScalars k) (by
      rintro _ ⟨g, h, a, ha, b, hb, e, rfl⟩
      simp [hδ h b hb, act ha e]) m
    refine (congrArg (X.copies.component l) this).trans ((DirectSum.component.of k ..).trans ?_)
    simp

abbrev differentials : X.Mod where
  carrier := Ω[X.A⁄k]
  deg := X.differentialDeg
  internal := X.isInternal_differentialDeg
  smul_mem {l n c _} hc m := Submodule.span_le (p := (X.differentialDeg (l + n)).comap (Algebra.lsmul k k _ c)) |>.2 (by
    rintro _ ⟨g, h, a, ha, b, hb, rfl, rfl⟩
    exact Submodule.subset_span ⟨l + g, h, c * a, X.mul_mem hc ha, b, hb, add_assoc .., mul_smul ..⟩) m

theorem D_mem {g : X.G} {a : X.A} (h : a ∈ X.deg g) : D k X.A a ∈ X.differentials.deg g :=
  Submodule.subset_span ⟨0, g, 1, X.one_mem, a, h, zero_add g, one_smul ..⟩

variable {X} {I : Ideal X.A}

theorem SmoothAlong.flatOn_differentials (h : X.SmoothAlong I) : X.FlatOn (X.zeros I) X.differentials := fun x hx =>
  have := h x hx
  .of_linearEquiv ((IsLocalizedModule.iso x.ideal.primeCompl (map k k X.A x.Ring)).extendScalarsOfIsLocalization x.ideal.primeCompl x.Ring)

variable [X.Projective] {ι : Type} [Fintype ι]

end RamanujanBound.Variety
