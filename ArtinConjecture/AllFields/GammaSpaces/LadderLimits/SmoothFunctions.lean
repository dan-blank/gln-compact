import ArtinConjecture.AllFields.GammaSpaces.LadderLimits.CoregularSequence
import ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Layers.SmoothFunctions
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Lim
open CategoryTheory Tr ArtinSoluble Iwasawa IsLocalRing

variable {p j : ℕ} {W R R' Γ : Type} [CommRing W] [CommRing R] [CommRing R'] [CommGroup Γ] [TopologicalSpace Γ] {φ : W →+* R} {L L' : Set Γ}
  {E E' : ModuleCat.{0} (Iwasawa W Γ)}

theorem aug_kills (v : E) : augIdeal W L ≤ Ideal.torsionOf _ _ v ↔ ∀ g ∈ L, (of W g - 1) • v = 0 := Ideal.span_le.trans Set.image_subset_iff

theorem isFunctions_congr {π : W} {φ' : W →+* R'} (hφ : IsTrunc φ π j) (hφ' : IsTrunc φ' π j) (h : IsFunctions φ L E) : IsFunctions φ' L E := by
  obtain ⟨i, hi⟩ : ∃ i : R ≃+* R', ∀ w, i (φ w) = φ' w := ⟨(RingHom.quotientKerEquivOfSurjective hφ.surjective).symm.trans
    ((Ideal.quotEquivOfEq (hφ.ker.trans hφ'.ker.symm)).trans (RingHom.quotientKerEquivOfSurjective hφ'.surjective)), by simp⟩
  obtain ⟨e, inj, ran, h⟩ := h
  refine ⟨(i.toAddMonoidHom.compLeft Γ).comp e, i.injective.comp_left.comp inj, Set.ext fun f => ⟨?_, fun ⟨a, b⟩ => ?_⟩, by simp [h, hi]⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨a, b⟩ := ran.le ⟨v, rfl⟩
    exact ⟨a.comp i, fun l hl x => congrArg i (b l hl x)⟩
  · exact ((Set.ext_iff.1 ran _).2 ⟨a.comp i.symm, fun l hl x => congrArg i.symm (b l hl x)⟩).imp fun v hv => by ext; simp [hv]

variable [Fact p.Prime] [PComplete p W] [IsFiniteZpModule p Γ]
include p

theorem semi_ext {f g : Iwasawa W Γ →+ R} (sf : Semi (Iwasawa W Γ) φ f) (sg : Semi (Iwasawa W Γ) φ g) {U V : OpenSubgroup Γ}
    (hf : ∀ a ∈ augIdeal W (U : Set Γ), f a = 0) (hg : ∀ a ∈ augIdeal W (V : Set Γ), g a = 0) (h : ∀ x, f (of W x) = g (of W x)) (a) : f a = g a := by
  have k (a) (h : proj (U ⊓ V) a = 0) : f a = g a := by
    have := (ker_proj (A := W) (U ⊓ V)).le h
    rw [hf a (Ideal.span_mono (Set.image_mono Set.inter_subset_left) this), hg a (Ideal.span_mono (Set.image_mono Set.inter_subset_right) this)]
  have this (z) : ∃ a, proj (U ⊓ V) a = z ∧ f a = g a := by
    induction z using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy => obtain ⟨⟨a, rfl, ha⟩, b, rfl, hb⟩ := And.intro hx hy; exact ⟨a + b, by simp [ha, hb]⟩
    | single x w =>
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨algebraMap W (Iwasawa W Γ) w • of W x, by rw [algebraMap_smul]; simp, by rw [sf, sg, h]⟩
  obtain ⟨b, e, hb⟩ := this (proj _ a)
  simpa [hb] using k (a - b) (by simp [e])

variable (φ L) in
theorem exists_isFunctions : ∃ E : ModuleCat.{0} (Iwasawa W Γ), IsFunctions φ L E := by
  let _ : SMul (Iwasawa W Γ) (Iwasawa W Γ →+ R) := ⟨fun a f => f.comp (.mulLeft a)⟩
  have ap (a b : Iwasawa W Γ) (f : Iwasawa W Γ →+ R) : (a • f) b = f (a * b) := rfl
  let _ : Module (Iwasawa W Γ) (Iwasawa W Γ →+ R) := .ofMinimalAxioms (fun _ _ _ => rfl) (by intros; ext; simp [ap, add_mul])
    (by intros; ext; simp only [ap]; congr 1; ring) (by intros; ext; simp [ap])
  let K : Submodule (Iwasawa W Γ) (Iwasawa W Γ →+ R) :=
    { carrier := {f | Semi (Iwasawa W Γ) φ f ∧ ∃ U : OpenSubgroup Γ, L ⊆ U ∧ ∀ a ∈ augIdeal W (U : Set Γ), f a = 0}
      zero_mem' := ⟨fun _ _ => (mul_zero _).symm, ⊤, fun _ _ => trivial, fun _ _ => rfl⟩
      add_mem' := fun ⟨s, U, l, h⟩ ⟨s', V, l', h'⟩ => ⟨fun w a => by simp only [AddMonoidHom.add_apply, s w, s' w, mul_add], U ⊓ V, Set.subset_inter l l', fun a m => by
        rw [AddMonoidHom.add_apply, h a (Ideal.span_mono (Set.image_mono Set.inter_subset_left) m), h' a (Ideal.span_mono (Set.image_mono Set.inter_subset_right) m), add_zero]⟩
      smul_mem' c f := fun ⟨s, U, l, h⟩ => ⟨fun w a => (congrArg f (mul_left_comm ..)).trans (s w _), U, l, fun a m => h _ (Ideal.mul_mem_left _ _ m)⟩ }
  refine ⟨.of _ K, .mk' (fun f x => f.1 (of W x)) fun _ _ => rfl, ?_, Set.ext fun f => ⟨?_, fun ⟨lc, inv⟩ => ?_⟩, fun w γ x f => ?_⟩
  · exact fun ⟨f, s, U, _, h⟩ ⟨g, s', V, _, h'⟩ e => Subtype.ext (AddMonoidHom.ext (semi_ext s s' h h' (congrFun e)))
  · rintro ⟨⟨f, s, U, l, h⟩, rfl⟩
    have (g) (hg : g ∈ U) (x) : f (of W (g * x)) = f (of W x) := by
      simpa [sub_mul, sub_eq_zero] using h _ (Ideal.mul_mem_right (of W x) _ (Ideal.subset_span ⟨g, hg, rfl⟩))
    exact ⟨(IsLocallyConstant.iff_exists_open _).2 fun x => ⟨(· / x) ⁻¹' U, U.isOpen.preimage (by fun_prop), by simp, fun z hz => by simpa using this _ hz x⟩,
      fun g hg => this g (l hg)⟩
  · have : ∀ᶠ g in nhds 1, ∀ x ∈ Set.univ, f (g * x) = f x := isCompact_univ.eventually_forall_of_forall_eventually fun x _ => by
      filter_upwards [(lc.comp_continuous continuous_mul).eventually_eq (1, x), (lc.comp_continuous continuous_snd).eventually_eq ((1 : Γ), x)] with z a b
      exact a.trans ((congrArg f (one_mul x)).trans b.symm)
    let U : OpenSubgroup Γ := ⟨IwasawaLayers.periods f, Subgroup.isOpen_of_mem_nhds _ (this.mono fun g h x => h x trivial)⟩
    let _ := φ.toAlgebra
    let ℓ := (MonoidAlgebra.basis (Γ ⧸ U.toSubgroup) W).constr W fun x => f x.out
    refine ⟨⟨(ℓ ∘ₗ (proj U).toLinearMap).toAddMonoidHom, fun w a => ?_, U, inv, fun a m => ?_⟩, funext fun x => ?_⟩
    · rw [algebraMap_smul]; exact (ℓ ∘ₗ (proj U).toLinearMap).map_smul w a
    · exact (congrArg ℓ ((ker_proj U).ge m)).trans ℓ.map_zero
    · obtain ⟨g, hg⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup x
      refine ((MonoidAlgebra.basis (Γ ⧸ U.toSubgroup) W).constr_basis W _ x).trans ?_
      rw [hg, mul_comm]; exact g.2 x
  · exact (congrArg f.1 (by rw [map_mul]; exact mul_assoc ..)).trans (f.2.1 w (of W (γ * x)))

variable [IsDomain W] [IsDiscreteValuationRing W] (hφ : IsTrunc φ p j)
include hφ

end ArtinAllFields.GammaSpaceModel.Lim
