import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.FreeProPSchreier
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.KernelAndConstants
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.DiscreteValuationCase

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable {p : ℕ} [Fact p.Prime]
theorem mul_comm_of_freeSys_lt_two {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (hP : ProP p G) {m : ℕ} {e : Fin m → (⊤ : Subgroup G)} (he : FreeSys p ⊤ m e) (hm : m < 2) (u v : G) : u * v = v * u := by
  have a : ∀ g : G, (∀ i, g * e i = e i * g) → ∀ y, g * y = y * g := fun g h y =>
    (Subgroup.topologicalClosure_minimal _ (t := Subgroup.centralizer {g}) ((Subgroup.closure_le _).2 (by
      rintro _ ⟨i, rfl⟩ _ rfl; exact h i)) (Set.isClosed_centralizer _) ((FreeGroupTowers.topologicalClosure_closure_freeSys_eq_top hP he).ge (Subgroup.mem_top y))) g rfl
  exact a u (fun i => (a _ (fun j => by rw [show j = i from Fin.ext (by omega)]) u).symm) v

theorem inertia_fixes_prime_pow_root (p2 : p ≠ 2) {k M Ω : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω] [IsAlgClosed Ω]
    (hA : Algebra.IsAlgebraic M Ω) {n : ℕ} (hG : IsFunctionFieldOfGenus k M n) (S : Finset (Place k M))
    (na : ∃ x y : Ω ≃ₐ[M] Ω, ¬ CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S (x * y * x⁻¹ * y⁻¹)) {V : Place k M} (hV : V ∈ S) {O : ValuationSubring Ω} {δ : Ω ≃ₐ[M] Ω}
    (hδ : CurveSurfaceGroup.Ine V O δ) (h1 : CurveSurfaceGroup.FixesMaxProPUnramifiedExtension p S δ) {r : Ω} {e : ℕ} {a : M} (ha : algebraMap M Ω a = r ^ p ^ e) : δ r = r := by
  classical
  obtain ⟨_, _, _, -⟩ := hG
  have hp : p.Prime := Fact.out
  have : IsAlgClosure M Ω := ⟨inferInstance, hA⟩
  obtain ⟨⟨ε, hε⟩, ⟨G, _, _, _, _, _, _, π, hπ⟩, hP⟩ := CurveSurfaceGroup.curveGroupExists_holds p k M Ω S
  obtain ⟨hP, hnu⟩ := hP G π hπ
  obtain ⟨γ, hγ⟩ := hnu ε hε V O hδ.1
  have pr : ∀ E, IsPrimitiveRoot (algebraMap M Ω (algebraMap k M (ε E))) (p ^ E) := fun E =>
    ((hε E).1.map_of_injective (algebraMap k M).injective).map_of_injective (algebraMap M Ω).injective
  have nz : ∀ E, NeZero (p ^ E) := fun E => ⟨pow_ne_zero _ hp.ne_zero⟩
  have ku : ∀ E (y : Ω) (b : M), y ≠ 0 → algebraMap M Ω b = y ^ p ^ E → ∀ g : Ω ≃ₐ[M] Ω, (g y / y) ^ p ^ E = 1 := fun E y b y0 hb g => by
    rw [div_pow, ← map_pow, ← hb, g.commutes, hb, div_self (pow_ne_zero _ y0)]
  by_contra hne
  have r0 : r ≠ 0 := fun e0 => hne (by simp [e0])
  let χ : (Ω ≃ₐ[M] Ω) →* rootsOfUnity (p ^ e) Ω := MonoidHom.mk' (fun g => rootsOfUnity.mkOfPowEq _ (ku e r a r0 ha g)) fun g g' =>
    Subtype.ext (Units.ext (by
      obtain ⟨i, -, hi⟩ := (pr e).eq_pow_of_pow_eq_one (ku e r a r0 ha g')
      show g (g' r) / r = g r / r * (g' r / r)
      rw [← hi, ← (eq_div_iff r0).1 hi, map_mul, map_pow, g.commutes]
      ring))
  have χc : IsLocallyConstant χ := (IsLocallyConstant.iff_eventually_eq _).2 fun s =>
    Filter.mem_of_superset (((stabilizer_isOpen_of_isIntegral (K := M) r).preimage (continuous_const_mul s⁻¹)).mem_nhds (by simp))
      fun t ht => Subtype.ext (Units.ext (congrArg (· / r) (s.symm_apply_eq.1 ht)))
  obtain ⟨t, ht⟩ := cutex_exists_isUnif V
  have fo : IsOfFinOrder (π γ) := isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ e, NeZero.pos _, by
    by_contra h2
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := G) (U := {π γ ^ p ^ e}ᶜ) isOpen_compl_singleton
      fun e => h2 e.symm
    obtain ⟨c, hc⟩ := hP U.toSubgroup U.isOpen inferInstance
    have := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen
    have := QuotientGroup.discreteTopology U.isOpen
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω t) (NeZero.pos (p ^ (c + e)))
    have y0 : y ≠ 0 := fun e0 => ht.1 (by simpa [e0, hp.ne_zero] using hy.symm)
    obtain ⟨m, -, hm⟩ := (pr _).eq_pow_of_pow_eq_one (ku _ y t y0 hy.symm δ)
    have pw := fun (P : Type) [Group P] [Finite P] (φ : _ →* P) a b =>
      (CurveSurfaceGroup.inertia_image_finite_pGroup_holds p k M Ω ε V hε).2.2 O γ δ t (c + e) m y P φ hγ hδ ht a b hy ((eq_div_iff y0).1 hm).symm
    have e1 := pw _ ((QuotientGroup.mk' U.toSubgroup).comp π) (hc.dvd.trans (pow_dvd_pow _ (by omega)))
      ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp hπ.1))
    have e2 := pw _ χ ((pr e).card_rootsOfUnity.dvd.trans (pow_dvd_pow _ (by omega))) χc
    rw [MonoidHom.comp_apply, (hπ.2.2 _).2 h1, map_one] at e1
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).1 ((orderOf_dvd_natCard ((QuotientGroup.mk' U.toSubgroup).comp π γ)).trans hc.dvd)
    refine hU ((QuotientGroup.eq_one_iff _).1 (orderOf_dvd_iff_pow_eq_one.1 (hi.dvd.trans (pow_dvd_pow _ (not_lt.1 fun l => hne ?_))))) rfl
    rw [orderOf_dvd_iff_pow_eq_one.1 (((orderOf_dvd_natCard (χ γ)).trans (pr e).card_rootsOfUnity.dvd).trans
      ((pow_dvd_pow p l.le).trans (hi ▸ orderOf_dvd_of_pow_eq_one e1.symm)))] at e2
    exact (div_eq_one_iff_eq r0).1 (congrArg (fun z => ((z.1 : Ωˣ) : Ω)) e2)⟩
  have hc : ∀ W : Place k M, ∃ g, CurveSurfaceGroup.IsCanonicalGeneratorAt₂ p ε W g ∧ (W = V → g = γ) := fun W => by
    by_cases h : W = V
    · exact ⟨γ, ⟨O, h ▸ hγ⟩, fun _ => rfl⟩
    · obtain ⟨P, hP⟩ := (CurveSurfaceGroup.inertia_image_finite_pGroup_holds p k M Ω ε W hε).1
      obtain ⟨g, hg⟩ := hnu ε hε W P hP
      exact ⟨g, ⟨P, hg⟩, fun c => absurd c h⟩
  choose g g1 g2 using hc
  let b : Fin S.card → Place k M := fun c => S.equivFin.symm c
  obtain ⟨v1, v2⟩ := CurveSurfaceGroup.cuspCharacterValues_holds p k M Ω G π S ε _ b (fun c => π (g (b c))) hπ hε
    ⟨Subtype.val_injective.comp S.equivFin.symm.injective,
      fun W => ⟨fun hW => ⟨S.equivFin ⟨W, hW⟩, by simp [b]⟩, by rintro ⟨c, rfl⟩; exact (S.equivFin.symm c).2⟩, fun c => ⟨_, g1 _, IsConj.refl _⟩⟩
  rw [← g2 (b (S.equivFin ⟨V, hV⟩)) (by simp [b])] at fo
  refine not_isOfFinOrder_puncture_generator v1 (not_lt.1 fun h2 => ?_) _ fo
  obtain ⟨m, z, hz, -⟩ := CurveSurfaceGroup.curveGroup_freeness_holds p k M Ω G π S hπ ⟨V, hV⟩
  have m2 : 2 ≤ m := not_lt.1 fun h => by
    obtain ⟨x, y, h3⟩ := na
    exact h3 ((hπ.2.2 _).1 (by simp [mul_comm_of_freeSys_lt_two hP hz h (π x) (π y)]))
  have x1 := FreeGroupTowers.torsion_eq_one_of_isFreeProPOfRank_of_isOfFinOrder ⟨p2, hP, m2, z, hz⟩ fo
  obtain ⟨l, ⟨l1, l2⟩, -⟩ := hz (Multiplicative (ZMod p)) (IsPGroup.of_card (n := 1) (by simp)) fun _ => .ofAdd 1
  have l0 : (l ⟨1, trivial⟩).toAdd = 0 := congrArg Multiplicative.toAdd (map_one l)
  obtain ⟨κ, μ, ⟨-, -, -, u1⟩, -, u2, -⟩ := CurveSurfaceGroup.cupProductNondegenerate_holds p G _ _ (S.equivFin ⟨V, hV⟩) v2 (fun y => (l ⟨y, trivial⟩).toAdd)
    ⟨l1.comp _, fun u _ v _ => congrArg Multiplicative.toAdd (map_mul l ⟨u, trivial⟩ ⟨v, trivial⟩)⟩
    (fun e0 => one_ne_zero ((congrArg Multiplicative.toAdd (l2 ⟨0, by omega⟩)).symm.trans (congrFun e0 _))) fun c => by
      rw [show c = S.equivFin ⟨V, hV⟩ from Fin.ext (by omega)]
      simp only [x1, l0]
  have := u1 1 1
  simp only [x1] at u2
  simp only [mul_one, l0, zero_mul, add_zero] at this
  exact u2 (left_eq_add.1 this)

end ProPGrothendieck.ProSigmaSurfaceGroups
