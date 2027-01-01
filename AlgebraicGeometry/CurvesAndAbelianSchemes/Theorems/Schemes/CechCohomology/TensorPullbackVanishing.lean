import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.Kunneth
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.EquivOfIso
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.OrderedAffineCover.ExistsOfCompactSmall
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinrank_eq_zero_of_iso_tensor_pullback_of_H0_eq_bot_of_subsingleton_HSucc


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

namespace CechFinrankIsoInvariance

theorem cechFinrank_eq_of_iso {R : Type} [CommRing R] {V : Scheme.{0}} (π : V ⟶ Spec (CommRingCat.of R))
    {M M' : V.Modules} (e : M ≅ M') (K : V.OrderedAffineCover) (n : ℕ) :
    (OModulePresheaf.ofModules π M).cechFinrank K n = (OModulePresheaf.ofModules π M').cechFinrank K n := by
  obtain ⟨⟨e0⟩, eS, -⟩ := AlgebraicGeometry.OModulePresheaf.nonempty_cechEquiv_ofModules_of_iso π e K
  cases n with
  | zero => rw [OModulePresheaf.cechFinrank_zero, OModulePresheaf.cechFinrank_zero]; exact e0.finrank_eq
  | succ i =>
    obtain ⟨ei⟩ := eS i
    rw [OModulePresheaf.cechFinrank_succ, OModulePresheaf.cechFinrank_succ]; exact ei.finrank_eq

end CechFinrankIsoInvariance

open CechFinrankIsoInvariance in
theorem solution
    {k : Type} [Field k] {X Y : Scheme.{0}}
    (πX : X ⟶ Spec (CommRingCat.of k)) (πY : Y ⟶ Spec (CommRingCat.of k)) [IsProper πX] [IsProper πY]
    (F : X.Modules) (hF : Scheme.Modules.IsInvertible F)
    (N : Y.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝔙 : Y.OrderedAffineCover)
    (hN0 : (OModulePresheaf.ofModules πY N).H0 𝔙 = ⊥ ∧ ∀ i : ℕ, Subsingleton ((OModulePresheaf.ofModules πY N).HSucc 𝔙 i))
    (hY0 : 0 < (OModulePresheaf.ofModules πY (𝟙_ Y.Modules)).cechFinrank 𝔙 0)
    (Φ : pullback πX πY ≅ pullback πX πY)
    (hΦ : Φ.hom ≫ pullback.fst πX πY ≫ πX = pullback.fst πX πY ≫ πX)
    (e : Nonempty ((Scheme.Modules.pullback (Φ.hom ≫ pullback.fst πX πY)).obj F ≅
      (Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗ (Scheme.Modules.pullback (pullback.snd πX πY)).obj N))
    (𝔘 : X.OrderedAffineCover) (n : ℕ) :
    (OModulePresheaf.ofModules πX F).cechFinrank 𝔘 n = 0 := by
  obtain ⟨e⟩ := e

  let πP : pullback πX πY ⟶ Spec (CommRingCat.of k) := pullback.fst πX πY ≫ πX
  have : IsProper πP := inferInstance
  have : IsSeparated πP := inferInstance
  have : CompactSpace ↥(pullback πX πY) := QuasiCompact.compactSpace_of_compactSpace πP
  obtain ⟨𝔚⟩ := AlgebraicGeometry.Scheme.nonempty_orderedAffineCover_of_compactSpace (pullback πX πY)

  have hNr : ∀ m : ℕ, (OModulePresheaf.ofModules πY N).cechFinrank 𝔙 m = 0 := by
    intro m
    cases m with
    | zero => rw [OModulePresheaf.cechFinrank_zero, hN0.1]; exact finrank_bot k _
    | succ i =>
      rw [OModulePresheaf.cechFinrank_succ]
      have := hN0.2 i
      exact Module.finrank_zero_of_subsingleton

  have hK1 := AlgebraicGeometry.OModulePresheaf.cechFinrank_tensor_pullback_eq_sum_mul_of_isProper πX πY F hF N hN 𝔘 𝔙 𝔚 n
  have hK1' : (OModulePresheaf.ofModules (pullback.fst πX πY ≫ πX)
      ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗ (Scheme.Modules.pullback (pullback.snd πX πY)).obj N)).cechFinrank
        𝔚 n = 0 := by
    rw [hK1]
    exact Finset.sum_eq_zero fun i _ => by rw [hNr, mul_zero]

  have hK2 := AlgebraicGeometry.OModulePresheaf.cechFinrank_tensor_pullback_eq_sum_mul_of_isProper πX πY F hF
    (𝟙_ Y.Modules) (Scheme.Modules.isInvertible_unit Y) 𝔘 𝔙 𝔚 n

  have hΦr := AlgebraicGeometry.OModulePresheaf.cechFinrank_ofModules_pullback_eq_of_isIso
    (pullback.fst πX πY ≫ πX) Φ.hom ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F) (hF.pullback _) 𝔚 𝔚 n
  rw [hΦ] at hΦr

  have e1 : (Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗ (Scheme.Modules.pullback (pullback.snd πX πY)).obj N ≅
      (Scheme.Modules.pullback Φ.hom).obj ((Scheme.Modules.pullback (pullback.fst πX πY)).obj F) :=
    e.symm ≪≫ ((Scheme.Modules.pullbackComp Φ.hom (pullback.fst πX πY)).app F).symm
  have e2 : (Scheme.Modules.pullback (pullback.fst πX πY)).obj F ≅
      (Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗
        (Scheme.Modules.pullback (pullback.snd πX πY)).obj (𝟙_ Y.Modules) :=
    (ρ_ _).symm ≪≫ whiskerLeftIso _ (Scheme.Modules.pullbackUnitIso (pullback.snd πX πY)).symm
  have r1 := cechFinrank_eq_of_iso (pullback.fst πX πY ≫ πX) e1 𝔚 n
  have r2 := cechFinrank_eq_of_iso (pullback.fst πX πY ≫ πX) e2 𝔚 n

  have hsum : ∑ i ∈ Finset.range (n + 1),
      (OModulePresheaf.ofModules πX F).cechFinrank 𝔘 i *
        (OModulePresheaf.ofModules πY (𝟙_ Y.Modules)).cechFinrank 𝔙 (n - i) = 0 := by
    rw [← hK2, ← r2, ← hΦr, ← r1]; exact hK1'
  have hterm := (Finset.sum_eq_zero_iff.mp hsum) n (Finset.mem_range.mpr (Nat.lt_succ_self n))
  rw [Nat.sub_self] at hterm
  rcases mul_eq_zero.mp hterm with h | h
  · exact h
  · exact absurd h (Nat.pos_iff_ne_zero.mp hY0)
end S_AlgebraicGeometry_OModulePresheaf_cechFinrank_eq_zero_of_iso_tensor_pullback_of_H0_eq_bot_of_subsingleton_HSucc
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.cechFinrank_eq_zero_of_iso_tensor_pullback_of_H0_eq_bot_of_subsingleton_HSucc
    {k : Type} [Field k] {X Y : Scheme.{0}}
    (πX : X ⟶ Spec (CommRingCat.of k)) (πY : Y ⟶ Spec (CommRingCat.of k)) [IsProper πX] [IsProper πY]
    (F : X.Modules) (hF : Scheme.Modules.IsInvertible F)
    (N : Y.Modules) (hN : Scheme.Modules.IsInvertible N)
    (𝔙 : Y.OrderedAffineCover)
    (hN0 : (OModulePresheaf.ofModules πY N).H0 𝔙 = ⊥ ∧ ∀ i : ℕ, Subsingleton ((OModulePresheaf.ofModules πY N).HSucc 𝔙 i))
    (hY0 : 0 < (OModulePresheaf.ofModules πY (𝟙_ Y.Modules)).cechFinrank 𝔙 0)
    (Φ : pullback πX πY ≅ pullback πX πY)
    (hΦ : Φ.hom ≫ pullback.fst πX πY ≫ πX = pullback.fst πX πY ≫ πX)
    (e : Nonempty ((Scheme.Modules.pullback (Φ.hom ≫ pullback.fst πX πY)).obj F ≅
      (Scheme.Modules.pullback (pullback.fst πX πY)).obj F ⊗ (Scheme.Modules.pullback (pullback.snd πX πY)).obj N))
    (𝔘 : X.OrderedAffineCover) (n : ℕ) :
    (OModulePresheaf.ofModules πX F).cechFinrank 𝔘 n = 0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_cechFinrank_eq_zero_of_iso_tensor_pullback_of_H0_eq_bot_of_subsingleton_HSucc.solution
end
