import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part26
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part58
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part59

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.O (mem_valuationSubring_of_isIntegral₃ eq_sum_kummer_eigencomponents primitiveRoot_pow_appr_eq_one_iff exists_pow_dvd_character_pow_iff_pow_dvd eventually_div_pow_lt exists_small_dominant_linear_term exists_algebraic_norm_sub_lt tlP seriesExpansionOfElement seriesExpansionOfElement_derivation constantCoeff_seriesExpansionOfElement)
open AbsoluteGrothendieck.L0 (Qb)
section
open PowerSeries Finset IntermediateField
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {O : Subgroup Y.Q} {ψ : O →* ℂ_[p]} {a : T.KK}
theorem mem_fx_ker_iff : a ∈ fx (Qb p) T.af (ψ.ker.map O.subtype) ↔ ∀ e : O, ψ e = 1 → T.af e a = a := by
  rw [tower_mem_fixedField_iff]
  exact ⟨fun h e o => h _ ⟨e, o, rfl⟩, by rintro h _ ⟨e, o, rfl⟩; exact h e o⟩
theorem af_eq_of_mem_fx_ker_of_character_eq (m : a ∈ fx (Qb p) T.af (ψ.ker.map O.subtype)) {e e' : O} (h : ψ e = ψ e') : T.af e a = T.af e' a := by
  have := mem_fx_ker_iff.1 m (e'⁻¹ * e) (by rw [map_mul, h, ← map_mul]; simp)
  conv_rhs => rw [← this]
  rw [← RingAut.mul_apply, ← map_mul]; simp
theorem af_apply_of_commute {σ : RingAut T.KK} (h : ∀ q, Commute σ (T.af q)) (q : Y.Q) (a : T.KK) : T.af q (σ a) = σ (T.af q a) := (DFunLike.congr_fun (h q).eq a).symm
theorem map_mem_fixedField_of_commute {σ : RingAut T.KK} (h : ∀ q, Commute σ (T.af q)) {V : Subgroup Y.Q} (m : a ∈ fx (Qb p) T.af V) : σ a ∈ fx (Qb p) T.af V :=
  (tower_mem_fixedField_iff T _ _).2 fun q o => by rw [af_apply_of_commute h, (tower_mem_fixedField_iff T _ _).1 m q o]
end
end
end ProPGrothendieck.CurveTowers.A.P
