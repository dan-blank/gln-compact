import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.OpenSubgroupAction
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open AbsoluteGrothendieck IntermediateField ProPGrothendieck.TowerLevels₃ Topology AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
theorem co_cm {p : ℕ} {Q E G : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [Group G] [TopologicalSpace G]
    {k κ : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosed κ] [Algebra.IsAlgebraic k κ] {j : Q →* E} (jc : Continuous j) (ji : Function.Injective j)
    {a : E →* MulAut Q} (kj : ∀ e x, j (a e x) = e * j x * e⁻¹) (r : E → κ → κ) (S : Finset κ) (ro : ∀ σ : κ ≃ₐ[k] κ, (∀ x ∈ S, σ x = x) → ∃ e, ⇑σ = r e) {𝓘}
    (w : SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} 𝓘 fun (σ : κ ≃ₐ[k] κ) c => ∃ e ∈ Set.univ, ⇑σ = r e ∧ c = a e) {F : G →* Q} (fo : IsOpenEmbedding F) (na : ∃ x y : G, x * y ≠ y * x) (R : OpenSubgroup E) (kR : a.ker ≤ R) (jR : ∀ d, j d ∈ R ↔ d ∈ F.range) :
    ∃ k₁ : IntermediateField k κ, FiniteDimensional k k₁ ∧ SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p {p} ((F ⁻¹' ·) '' 𝓘) fun (σ : κ ≃ₐ[k₁] κ) c => ∃ e ∈ R, ⇑σ = r e ∧ ∀ u, F (c u) = a e (F u) := by
  classical
  obtain ⟨Ω, _, _, _, M, C, θ, h, ⟨v, c, su, ke, -, rfl⟩, w⟩ := w
  let _ := θ.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω := .of_algebraMap_eq fun x => (θ.commutes x).symm
  have := v.2.2.2.1
  have := Ge_normal₃ M
  have := compactSpace_Ge M
  have := isGalois_of_isAlgClosed_of_charZero M
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  have iR : ∀ e ∈ R, ∀ e', (∀ u, e * j (h u) * e⁻¹ = e' * j (h u) * e'⁻¹) → e' ∈ R := fun e m e' z =>
    (R.toSubgroup.mul_mem_cancel_left (inv_mem m)).1 (kR (MulEquiv.ext (su.forall.2 fun u => ji (by
      rw [kj]
      calc _ = e⁻¹ * (e' * j (h u) * e'⁻¹) * e := by group
        _ = _ := by rw [← z]; simp [mul_assoc]))))
  have w' : ∀ (s : Ω ≃ₐ[M] Ω) (σ : κ ≃ₐ[k] κ) e, (∀ y, θ (σ y) = s (θ y)) → ⇑σ = r e → ∃ d, (∀ u v : ProPGrothendieck.Ge M, v.1 = s * u.1 * s⁻¹ → h v = d * a e (h u) * d⁻¹) ∧
      ∀ u, j (h (MulAut.conjNormal s u)) = j d * e * j (h u) * (j d * e)⁻¹ := fun s σ e x y =>
    let ⟨d, z⟩ := w s σ _ x ⟨e, trivial, y, rfl⟩; ⟨d, z, fun u => by rw [z u _ rfl, map_mul, map_mul, map_inv, kj]; group⟩
  obtain ⟨H, o, m⟩ := MarkedSurfaceGroups.exists_openSubgroup_acting_as_conj (ProPGrothendieck.Ge M) (j.comp h) (jc.comp c) R ((mem_nhds_one_galois_iff_exists_finset _).2 ⟨S.image θ, fun s z => by
    have y : ∀ y, θ ((s.restrictScalars k).restrictNormal κ y) = s (θ y) := AlgEquiv.restrictNormal_commutes (s.restrictScalars k) κ
    obtain ⟨e, x⟩ := ro _ fun x b => θ.injective ((y x).trans (z _ (Finset.mem_image_of_mem _ b)))
    obtain ⟨d, -, z⟩ := w' s _ e y x
    exact ⟨_, z⟩⟩)
  obtain ⟨k₁, fd, M₁, i, e, v₁, f⟩ := exists_curve_fixed_by_open_subgroup (κ := κ) v H o
  have := v₁.2.2.2.1
  have := compactSpace_Ge M₁
  obtain ⟨ρ, r1, r2, r0, r3, r4⟩ := klR (C := C) (M := M₁) (fun x => ⟨(·.restrictScalars k), (·.tower_top k₁)⟩) i e
  have fin : {W : ValuationSubring M₁ | W.comap i ∈ C}.Finite := by
    have l : M ≤ M₁.restrictScalars k := fun x b => (show (i ⟨x, b⟩).1 = x from e _) ▸ (i ⟨x, b⟩).2
    have : Algebra.EssFiniteType k₁ M₁ := essFiniteType_iff.2 v₁.1
    have z : Algebra.EssFiniteType k M₁ := .comp k k₁ M₁
    obtain rfl : i = (inclusion l : M →+* M₁.restrictScalars k) := RingHom.ext fun x => Subtype.ext (e x)
    exact klF l (essFiniteType_iff.1 z) v.2.2.2.2
  generalize {W : ValuationSubring M₁ | W.comap i ∈ C} = D at r3 fin
  have g : ∀ s : ProPGrothendieck.Ge M, s ∈ ρ.range ↔ h s ∈ F.range := fun s => by
    have cn : ∀ u, j.comp h (MulAut.conjNormal s.1 u) = j (h s) * j (h u) * (j (h s))⁻¹ := fun u => by rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul, ← map_mul]; rfl
    refine ⟨?_, fun a => r4 s ((f _).1 ((m _).2 ⟨_, (jR _).2 a, cn⟩))⟩
    rintro ⟨t, rfl⟩
    obtain ⟨q, a, b⟩ := (m _).1 ((f (ρ t).1).2 fun x u => (r0 t x).trans (t.1.commutes ⟨x, u⟩))
    exact (jR _).1 (iR q a _ fun u => (b u).symm.trans (cn u))
  let φ : ProPGrothendieck.Ge M₁ →* G := (MonoidHom.ofInjective fo.injective).symm.toMonoidHom.comp ((h.comp ρ).codRestrict _ fun t => (g _).1 ⟨t, rfl⟩)
  have fe : ∀ t, F (φ t) = h (ρ t) := fun t => MonoidHom.apply_ofInjective_symm fo.injective _
  have c1 : Continuous φ := fo.isInducing.continuous_iff.2 ((c.comp r1).congr fun t => (fe t).symm)
  have lf : ∀ x s, h s = F x → ∃ t, ρ t = s ∧ φ t = x := fun x s o => by
    obtain ⟨t, rfl⟩ := (g s).2 ⟨x, o.symm⟩
    exact ⟨t, rfl, fo.injective ((fe t).trans o)⟩
  have s1 : Function.Surjective φ := fun x => let ⟨s, o⟩ := su (F x); let ⟨t, _, u⟩ := lf x s o; ⟨t, u⟩
  have op : IsOpen (ρ.range : Set (ProPGrothendieck.Ge M)) := (Set.ext g : _ = h ⁻¹' F.range) ▸ fo.isOpen_range.preimage c
  rw [klE] at ke
  have kφ : φ.ker = NuS M₁ D {p} := by
    rw [klE]
    exact le_antisymm (fun t z => klB ρ r1 r2 op (fun s b => (g s).2 ((show h s = 1 from ke.ge b) ▸ one_mem _)) (fun _ u g => klS g.1 rfl u) r3.le le_rfl (ke.le ((fe t).symm.trans ((congrArg F z).trans (map_one F)))))
      fun t z => fo.injective ((fe t).trans ((show h (ρ t) = 1 from ke.ge (klA ρ r1 r3.ge z)).trans (map_one F).symm))
  have iv : ∀ V : ValuationSubring Ω, F ⁻¹' (h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1}) = φ '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1} := fun V => Set.ext fun x => ⟨fun ⟨s, u, o⟩ => by
    obtain ⟨t, rfl, rfl⟩ := lf x s o
    exact ⟨t, fun x y => r0 t x ▸ u x y, rfl⟩, fun ⟨t, u, o⟩ => ⟨ρ t, fun x y => (r0 t x).symm ▸ u x y, (fe t).symm.trans (congrArg F o)⟩⟩
  refine ⟨k₁, fd, Ω, _, _, ‹_›, M₁, D, IsScalarTower.toAlgHom k₁ κ Ω, φ, ⟨⟨v₁.1, v₁.2.1, v₁.2.2.1, v₁.2.2.2.1, fin⟩, c1, s1, kφ, ?_, Set.ext fun H => ⟨?_, ?_⟩⟩, ?_⟩
  · obtain ⟨x, y, u⟩ := na
    obtain ⟨x, rfl⟩ := s1 x
    obtain ⟨y, rfl⟩ := s1 y
    exact ⟨x, y, fun m => u (by simpa [mul_inv_eq_iff_eq_mul] using (show φ _ = 1 from kφ.ge m))⟩
  · rintro ⟨_, ⟨V, b, rfl⟩, rfl⟩
    exact ⟨V, ⟨b.1, fun x y => b.2 x (y.restrictScalars k)⟩, iv V⟩
  · rintro ⟨V, b, rfl⟩
    exact ⟨_, ⟨V, ⟨b.1, fun x y => b.2 x (y.tower_top k₁)⟩, rfl⟩, iv V⟩
  rintro s σ c' a₀ ⟨e₀, m₀, b, d⟩
  let s₀ : Ω ≃ₐ[M] Ω := .ofRingEquiv (f := s.toRingEquiv) fun x => show s x.1 = x.1 from e x ▸ s.commutes (i x)
  obtain ⟨z, hq, hz⟩ := w' s₀ (σ.restrictScalars k) e₀ a₀ b
  obtain ⟨o₁, m₁, e₁⟩ := (m s₀).1 ((f s₀).2 fun x u => s.commutes ⟨x, u⟩)
  obtain ⟨z, rfl⟩ := (jR z).1 ((R.toSubgroup.mul_mem_cancel_right m₀).1 (iR _ m₁ _ fun u => (e₁ u).symm.trans (hz u)))
  refine ⟨z, fun u t y => fo.injective ?_⟩
  rw [map_mul, map_mul, map_inv, d, fe, fe]
  exact hq (ρ u) (ρ t) (AlgEquiv.ext fun x => by rw [r0, y, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, r0]; rfl)
theorem co_sep {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] {H : Subgroup E} (c : IsCompact (H : Set E)) {U : Set E} (o : IsOpen U) (l : ↑H ⊆ U) :
    ∃ R : OpenSubgroup E, H ≤ R ∧ ↑R ⊆ U := by
  obtain ⟨W, w, a⟩ := compact_open_separated_mul_right c o l
  obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 w)
  exact ⟨⟨H ⊔ V.toSubgroup, Subgroup.isOpen_mono le_sup_right V.isOpen⟩, le_sup_left, (Subgroup.mul_normal H V.toSubgroup).le.trans ((Set.mul_subset_mul_left (v.trans interior_subset)).trans a)⟩
end ProPGrothendieck.MotivicMarkedExtensions
