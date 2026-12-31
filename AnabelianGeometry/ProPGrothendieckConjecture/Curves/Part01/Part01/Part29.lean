import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part25
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part27
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part28

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G
open ProPGrothendieck.CurveTowers.O (eq_Z)
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {x : T.KK}
variable {X : CurveTowers.S.CharPTower p} {A : Subring T.KK} {r : A →+* X.E} {ρ : Y.Q →* X.F} (h : p0B T v D x X A r ρ)
def p0U (_ : p0B T v D x X A r ρ) (V : ValuationSubring T.KK) (w : ValuationSubring X.E) : Prop := IsPlaceTrivialOnConstants (Qb p) V ∧ IsPlaceTrivialOnConstants X.k w ∧ ∀ W, IsSpecialFibrePoint₂ p v W → (∀ a : A, a.1 ∈ W ↔ r a ∈ w) → PlaceLiesInResidueDisc (fx (Qb p) T.af ρ.ker) x W V
variable {V V' W W' : ValuationSubring T.KK} {w w' : ValuationSubring X.E} {O : OpenSubgroup Y.Q} {y : T.KK}
theorem exists_act_eq_primitiveRoot_pow_smul {ζ : Qb p} (z : IsPrimitiveRoot ζ p) (y0 : y ≠ 0) (m : y ^ p ∈ fx (Qb p) T.af O) {u} (i : u ∈ O) : ∃ k : ℕ, T.af u y = ζ ^ k • y := by
  obtain ⟨k, -, e⟩ := (z.map_of_injective (algebraMap _ T.KK).injective).eq_pow_of_pow_eq_one (ξ := T.af u y / y) (by rw [div_pow, ← map_pow, (tower_mem_fixedField_iff T _ _).1 m u i, div_self (pow_ne_zero _ y0)])
  exact ⟨k, by rw [Algebra.smul_def, map_pow, e, div_mul_cancel₀ _ y0]⟩
include h
variable (ds : OrdinaryDiscs)
include ds
end ProPGrothendieck.CurveTowers.A.P
