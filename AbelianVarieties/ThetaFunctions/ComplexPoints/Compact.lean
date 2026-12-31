import AbelianVarieties.ThetaFunctions.Reduction.ValuativeLift
import AbelianVarieties.ThetaFunctions.ComplexPoints.PointwiseConvergence

namespace Five.ComplexPointConvergence

open CategoryTheory AlgebraicGeometry MonObj ValuativeLift Filter Topology TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F R S T : Type} [Field F] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S] [CommRing T]
  [Algebra F T] {X Y : Over (Spec (.of F))}

variable (F R) in
noncomputable abbrev sO : Over (Spec (.of F)) := Over.mk (sp (algebraMap F R))

noncomputable def tr (φ : R →ₐ[F] S) : sO F S ⟶ sO F R :=
  Over.homMk (sp φ.toRingHom) ((sp_comp _ _).symm.trans (congrArg sp φ.comp_algebraMap))

theorem tr_comp (φ : R →ₐ[F] S) (ψ : S →ₐ[F] T) : tr (ψ.comp φ) = tr ψ ≫ tr φ :=
  Over.OverMorphism.ext (sp_comp φ.toRingHom ψ.toRingHom)

noncomputable abbrev lf (h : sO F R ⟶ X) : Spec (.of R) ⟶ X.left := h.left

theorem exists_alg (θ : sO F R ⟶ X) {P : sO F S ⟶ X} {z : R →+* S} (h : lf P = sp z ≫ lf θ) :
    ∃ w : R →ₐ[F] S, P = tr w ≫ θ ∧ ∀ a, w a = z a := by
  have h0 : lf θ ≫ X.hom = sp (algebraMap F R) := Over.w θ
  have h1 : sp (z.comp (algebraMap F R)) = sp (algebraMap F S) := by
    rw [sp_comp, ← h0, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (specMap_inj₄ h1)⟩, Over.OverMorphism.ext h, fun _ => rfl⟩

theorem exists_chart_at {Ω : Type} [Field Ω] [Algebra F Ω] (P : sO F Ω ⟶ X) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra F R) (θ : sO F R ⟶ X) (_ : IsOpenImmersion (lf θ))
      (w : R →ₐ[F] Ω), P = tr w ≫ θ := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := lf P (IsLocalRing.closedPoint Ω)) trivial
  obtain ⟨a, ha⟩ := exists_eq_specMap₃ (R := F) (S := R) (θ ≫ X.hom)
  let _ := a.toAlgebra
  obtain ⟨z, hz⟩ := local_rep (R := R) θ _ hy
  obtain ⟨w, hw, -⟩ := exists_alg (R := R) (Over.homMk θ ha) hz
  exact ⟨R, _, _, _, ‹_›, w, hw⟩

variable [Algebra F ℂ]

theorem loc (θ : sO F R ⟶ X) [IsOpenImmersion (lf θ)] (h : sO F S ⟶ X) {Ω : Type} [Field Ω]
    {z₀ : S →+* Ω} {w₀ : R →+* Ω} (e : sp z₀ ≫ lf h = sp w₀ ≫ lf θ) :
    ∃ (f : S) (g : R → S) (k : R → ℕ), z₀ f ≠ 0 ∧ (∀ a, w₀ a * z₀ f ^ k a = z₀ (g a)) ∧
      ∀ z : S →ₐ[F] ℂ, z f ≠ 0 → ∃ w, tr z ≫ h = tr w ≫ θ ∧ ∀ a, w a = z (g a) / z f ^ k a := by
  obtain ⟨f, h1, h2⟩ := exists_basic ((lf θ).isOpenEmbedding.isOpen_range.preimage (lf h).continuous)
    (q := PrimeSpectrum.comap z₀ (IsLocalRing.closedPoint Ω))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint Ω)) e).symm⟩
  obtain ⟨g, k, h3⟩ := away (lf θ) (lf h) f h2
  have h0 : z₀ f ≠ 0 := fun e => h1 (Ideal.mem_comap.2 (e ▸ Ideal.zero_mem _))
  refine ⟨f, g, k, h0, ?_, fun z hz => ?_⟩
  · obtain ⟨w, h4, h5⟩ := h3 Ω z₀ h0
    rwa [rep_unique _ (e.symm.trans h4)]
  · obtain ⟨w, h4, h5⟩ := h3 ℂ z.toRingHom hz
    obtain ⟨u, h6, h7⟩ := exists_alg θ (P := tr z ≫ h) h4
    exact ⟨u, h6, fun a => by rw [h7, eq_div_iff (pow_ne_zero _ hz)]; exact h5 a⟩

scoped instance : TopologicalSpace (sO F ℂ ⟶ X) where
  IsOpen U := ∀ (R : Type) [CommRing R] [Algebra F R] (h : sO F R ⟶ X),
    IsOpen ((fun w : R →ₐ[F] ℂ => tr w ≫ h) ⁻¹' U)
  isOpen_univ _ _ _ _ := isOpen_univ
  isOpen_inter _ _ h1 h2 R _ _ h := (h1 R h).inter (h2 R h)
  isOpen_sUnion s hs R _ _ h := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun t ht => hs t ht R h

theorem cont_tr (h : sO F R ⟶ X) : Continuous fun w : R →ₐ[F] ℂ => tr w ≫ h :=
  ⟨fun _ hU => hU R h⟩

theorem cont_of {Z : Type} [TopologicalSpace Z] {c : (sO F ℂ ⟶ X) → Z}
    (hc : ∀ (R : Type) [CommRing R] [Algebra F R] (h : sO F R ⟶ X),
      Continuous fun w : R →ₐ[F] ℂ => c (tr w ≫ h)) : Continuous c :=
  ⟨fun _ hU R _ _ h => hU.preimage (hc R h)⟩

theorem cont_comp (φ : X ⟶ Y) : Continuous fun P : sO F ℂ ⟶ X => P ≫ φ :=
  cont_of fun _ _ _ h => by simpa only [Category.assoc] using cont_tr (h ≫ φ)

theorem open_emb (θ : sO F R ⟶ X) [IsOpenImmersion (lf θ)] :
    IsOpenEmbedding fun w : R →ₐ[F] ℂ => tr w ≫ θ := by
  have inj : Function.Injective fun w : R →ₐ[F] ℂ => tr w ≫ θ := fun w w' e =>
    AlgHom.coe_ringHom_injective (rep_unique (lf θ) (congrArg lf e))
  refine .of_continuous_injective_isOpenMap (cont_tr θ) inj fun V hV S _ _ h => ?_
  rw [isOpen_iff_mem_nhds]
  rintro z₀ ⟨w₀, hw, e⟩
  obtain ⟨f, g, k, h0, -, h1⟩ := loc θ h (congrArg lf e.symm)
  have := Nonempty.intro w₀
  choose! W h2 h3 using h1
  have h4 : ∀ᶠ z in 𝓝 z₀, z f ≠ 0 := (cont_ev f).continuousAt.eventually_ne h0
  have h5 : Tendsto W (𝓝 z₀) (𝓝 w₀) := tendsto_iff.2 fun a => by
    rw [inj (e.trans (h2 z₀ h0)), h3 z₀ h0]
    exact (((cont_ev (g a)).tendsto z₀).div (((cont_ev f).tendsto z₀).pow _)
      (pow_ne_zero _ h0)).congr' (h4.mono fun z hz => (h3 z hz a).symm)
  filter_upwards [h4, h5.eventually (hV.mem_nhds hw)] with z h6 h7
  exact ⟨W z, h7, (h2 z h6).symm⟩

theorem mul_tr [MonObj X] (θ : sO F R ⟶ X) (κ : sO F S ⟶ X) (u : R →ₐ[F] ℂ) (w : S →ₐ[F] ℂ) :
    (tr u ≫ θ) * (tr w ≫ κ) =
      tr (productMap u w) ≫ ((tr includeLeft ≫ θ) * (tr includeRight ≫ κ)) := by
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← tr_comp, ← tr_comp,
    Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]

theorem cont_product : Continuous fun x : (R →ₐ[F] ℂ) × (S →ₐ[F] ℂ) => productMap x.1 x.2 :=
  emb.continuous_iff.2 (continuous_pi fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simpa using continuous_const
    | tmul a b => exact ((cont_ev a).comp continuous_fst).mul ((cont_ev b).comp continuous_snd)
    | add a b h k => exact (h.add k).congr fun x => (map_add _ _ _).symm)

instance [GrpObj X] : IsTopologicalGroup (sO F ℂ ⟶ X) where
  continuous_inv := cont_comp _
  continuous_mul := continuous_iff_continuousAt.2 fun ⟨P, Q⟩ => by
    obtain ⟨R, _, _, θ, _, u, rfl⟩ := exists_chart_at P
    obtain ⟨S, _, _, κ, _, w, rfl⟩ := exists_chart_at Q
    refine (((open_emb θ).prodMap (open_emb κ)).continuousAt_iff (x := (u, w))).1
      (Continuous.continuousAt ?_)
    exact ((cont_tr _).comp cont_product).congr fun x => (mul_tr θ κ x.1 x.2).symm

section
variable {α : Type} (𝒰 : Ultrafilter α)

local notation "E" => Germ (𝒰 : Filter α) ℂ

end

end Five.ComplexPointConvergence
