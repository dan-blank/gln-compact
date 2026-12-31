import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part26
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CyclotomicTwistForms

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.SurfaceActionWeightCriterion (level_places_extend_and_restrict place_valuation_lt_one_iff_of_comap_eq₂ exists_openNormalSubgroup_fixes valuation_map_lt_one_iff_of_mem_iff₂)
open ProPGrothendieck.AbsoluteGenusZero.N (place_iff_algebraMap_mem_and_ne_top)
section
variable {k F : Type} [Field k] [IsAlgClosed k]
variable [CharZero k] [Field F] [Algebra k F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsScalarTower k (RatFunc k) F] (φ : F ≃+* F)
theorem exists_map_algebraMap_eq_algebraMap₃ (c : k) : ∃ b, φ (algebraMap k F c) = algebraMap k F b := const_of_regular fun V => by
  obtain ⟨r, e⟩ := IsAlgClosed.exists_pow_nat_eq c (ord V (φ (algebraMap k F c))).natAbs.succ_pos
  have := ord_pow V (φ (algebraMap k F r)) (ord V (φ (algebraMap k F c))).natAbs.succ
  rw [← map_pow, ← map_pow, e] at this
  exact (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, this⟩ (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)).ge
end
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p}
section
variable (T : BranchedGaloisCover (Qb p) Y.Q) {τ : RingAut T.KK} {s : Y.Q} (h : ∀ d a, τ (T.af (s * d * s⁻¹) a) = T.af d (τ a))
include h
theorem exists_ringEquiv_fixedField_of_normal (N : Subgroup Y.Q) (n : N.Normal) : ∃ φ : fx (Qb p) T.af N ≃+* fx (Qb p) T.af N, ∀ a, (φ a).1 = τ a := exists_ringEquiv_restrict_of_range_stable (fx (Qb p) T.af N).val.toRingHom τ fun w => by
  have : ∀ w, w ∈ Set.range (fx (Qb p) T.af N).val.toRingHom ↔ ∀ d ∈ N, T.af d w = w := fun w => Iff.trans ⟨fun ⟨a, e⟩ => e ▸ a.2, fun m => ⟨⟨w, m⟩, rfl⟩⟩ (tower_mem_fixedField_iff T N w)
  rw [this, this]
  exact ⟨fun o d m => τ.injective (by rw [← o _ (n.conj_mem' d m s), ← h]; congr 3; group), fun o d m => by rw [← h, o _ (n.conj_mem d m s)]⟩
theorem exists_map_algebraMap_eq_algebraMap (c : Qb p) : ∃ b : Qb p, τ (algebraMap _ _ c) = algebraMap _ _ b := by
  obtain ⟨φ, e⟩ := exists_ringEquiv_fixedField_of_normal T h ⊤ inferInstance
  obtain ⟨_, _, _, _, -⟩ := T.curveCondition
  exact (exists_map_algebraMap_eq_algebraMap₃ φ c).imp fun b o => (e (algebraMap _ _ c)).symm.trans (congrArg Subtype.val o)
end
end ProPGrothendieck.CurveTowers.A.P
