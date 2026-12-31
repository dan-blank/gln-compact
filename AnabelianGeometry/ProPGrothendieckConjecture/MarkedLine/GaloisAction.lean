import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.TowerAutomorphism
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part18

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {n : ℕ} {x : Fin n → Q}
  {k κ : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] {ζ ζ' : ℕ → κ} {a : Fin n → k} (T : MarkedPuncturedLine p x ζ a) (T' : MarkedPuncturedLine p x ζ' a)
omit [CharZero k] in
theorem ac_eq {Ω : Type} [Field Ω] [Algebra k Ω] (θ : κ →ₐ[k] Ω) : ∃ ε : κ ≃ₐ[k] algebraicClosure k Ω, ∀ y, (ε y : Ω) = θ y := by
  have := IsAlgClosure.isAlgClosed k (K := κ)
  let f : κ →ₐ[k] algebraicClosure k Ω := θ.codRestrict (algebraicClosure k Ω).toSubalgebra fun y => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic y).algHom θ)
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower k κ (algebraicClosure k Ω) := .of_algebraMap_eq fun c => (f.commutes c).symm
  have : Algebra.IsAlgebraic κ (algebraicClosure k Ω) := .tower_top (K := k) κ
  exact ⟨.ofBijective f IsAlgClosed.algebraMap_bijective_of_isIntegral, fun _ => rfl⟩
omit [Fact p.Prime] in
theorem ac_pi : ∃ π : (T.Ω ≃ₐ[T.M] T.Ω) →* (κ ≃ₐ[k] κ), Continuous π ∧ Function.Surjective π ∧ (∀ s y, T.θ (π s y) = s (T.θ y)) ∧ π.ker ≤ Ge T.M := by
  classical
  obtain ⟨ε, e⟩ := ac_eq T.θ
  have : Algebra.IsAlgebraic k⟮T.z.1⟯ T.Ω := by rw [T.gen]; infer_instance
  have cv := (FinitelyGeneratedFields.Cv_adjoin_of_transcendental T.z.1 fun h => T.tr ((isAlgebraic_algHom_iff T.M.val Subtype.val_injective).1 h)).2.2.1
  rw [T.gen] at cv
  let π := ε.symm.autCongr.toMonoidHom.comp (restrictToConstants T.M)
  have h : ∀ s y, T.θ (π s y) = s (T.θ y) := fun s y => by
    rw [← e, ← e]; exact congrArg _ (ε.apply_symm_apply _)
  refine ⟨π, continuous_of_continuousAt_one _ fun U hU => ?_, ε.symm.autCongr.surjective.comp (restrictToConstants_surjective₂ T.M cv), h, fun s o => (mem_Ge_iff_fixes_algebraic _ _).2 fun y m => ?_⟩
  · rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
    obtain ⟨S, hS⟩ := hU
    exact (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S.image T.θ, fun s o => hS _ fun y m => T.θ.injective ((h _ _).trans (o _ (Finset.mem_image_of_mem _ m)))⟩
  · obtain ⟨c, o'⟩ := ε.surjective ⟨y, mem_algebraicClosure_iff.2 m⟩
    obtain rfl : T.θ c = y := (e c).symm.trans (congrArg Subtype.val o')
    rw [← h, o]; rfl
end
theorem ac_of : CompatibleRootsOfUnityExist₃ → KummerCharactersInertiaOnLine → MarkedLineOuterActionExists := by
  intro ru ti p _ Q _ _ _ _ _ _ n x mk pp k κ _ _ _ _ _ ζ a T
  have := IsAlgClosure.isAlgClosed k (K := κ)
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap k _).injective
  have := isGalois_of_isAlgClosed_of_charZero T.M
  have N := Ge_normal₃ T.M
  have := compactSpace_Ge T.M
  obtain ⟨π, pc, ps, pe, pk⟩ := ac_pi T
  choose β b1 b2 using fun s : T.Ω ≃ₐ[T.M] T.Ω => ac_st T T (s.restrictScalars k) (s.commutes T.z) ru ti pp (la := ck p (π s)) fun m =>
    (pe s _).symm.trans (by rw [((ru p κ).2 ζ T.ep).2.2.2.2, map_pow])
  have b : ∀ s (u v : Ge T.M), v.1 = s * u.1 * s⁻¹ → T.h v = β s (T.h u) := fun s u v e => b2 s u v fun y => by simp [e]
  have b' : ∀ s u, β s (T.h u) = T.h ⟨_, N.conj_mem _ u.2 s⟩ := fun s u => (b s u _ rfl).symm
  have q : Continuous (Prod.map (id : (T.Ω ≃ₐ[T.M] T.Ω) → _) T.h) := continuous_id.prodMap T.hc
  refine ⟨⟨_, π, .mk' β fun s t => MulEquiv.ext (T.hs.forall.2 fun u => by simp [b', mul_assoc]), pc, ps,
    (q.isClosedMap.isQuotientMap q (Function.surjective_id.prodMap T.hs)).continuous_iff.2 ((T.hc.comp (Continuous.subtype_mk (by fun_prop) _)).congr fun z => (b' z.1 z.2).symm),
    b1, fun s o => ⟨T.h ⟨s, pk o⟩, T.hs.forall.2 fun u => (b' s u).trans (by rw [id, ← map_mul, ← map_inv, ← map_mul]; rfl)⟩⟩, fun σ c => exists_congr fun s => and_congr
      ⟨fun h => AlgEquiv.ext fun y => T.θ.injective ((pe s y).trans (h y).symm), fun h => h ▸ pe s⟩ ⟨fun h => funext (T.hs.forall.2 fun u => (b' s u).trans (h _ _ rfl)), fun h => h ▸ b s⟩⟩
end ProPGrothendieck.MarkedLine
