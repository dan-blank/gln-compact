import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.GaloisAutomorphisms.FiniteExtensionAutomorphisms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.SpectralNorms.ClosedFiniteExtensions
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.ShiftedPolynomials
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.GaloisPreliminaries
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.CompletedUnramifiedField

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def rootOfP (m : ℕ) : PadicAlgCl p :=
  if h : 0 < m then Classical.choose (IsAlgClosed.exists_pow_nat_eq ((p : ℕ) : PadicAlgCl p) h)
  else 1

theorem rootOfP_pow {m : ℕ} (hm : 0 < m) : rootOfP p m ^ m = (p : PadicAlgCl p) := by
  unfold rootOfP
  rw [dif_pos hm]
  exact Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq ((p : ℕ) : PadicAlgCl p) hm)

variable (p) in
def rootOfPPadicComplex (m : ℕ) : ℂ_[p] := ((rootOfP p m : PadicAlgCl p) : ℂ_[p])

theorem rootOfPPadicComplex_pow {m : ℕ} (hm : 0 < m) : rootOfPPadicComplex p m ^ m = (p : ℂ_[p]) := by
  unfold rootOfPPadicComplex
  rw [PadicComplex.coe_eq, ← map_pow, rootOfP_pow hm, map_natCast]

theorem rootOfPPadicComplex_norm_pow {m : ℕ} (hm : 0 < m) : ‖rootOfPPadicComplex p m‖ ^ m = (p : ℝ)⁻¹ := by
  rw [← norm_pow, rootOfPPadicComplex_pow hm, padicComplex_norm_prime₄]

theorem rootOfPPadicComplex_norm_pos {m : ℕ} (hm : 0 < m) : 0 < ‖rootOfPPadicComplex p m‖ := by
  rcases (norm_nonneg (rootOfPPadicComplex p m)).lt_or_eq with h | h
  · exact h
  · have h1 := rootOfPPadicComplex_norm_pow (p := p) hm
    rw [← h, zero_pow hm.ne'] at h1
    have : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
    linarith

theorem rootOfPPadicComplex_norm_lt {m : ℕ} (hm : 0 < m) : ‖rootOfPPadicComplex p m‖ < 1 := by
  by_contra h
  rw [not_lt] at h
  have h1 := rootOfPPadicComplex_norm_pow (p := p) hm
  have h2 : (1 : ℝ) ≤ ‖rootOfPPadicComplex p m‖ ^ m := one_le_pow₀ h
  have h3 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  linarith

variable (p) in
def adjoinRootOfP (m : ℕ) : IntermediateField (completedMaxUnramified p) ℂ_[p] :=
  IntermediateField.adjoin (completedMaxUnramified p) {rootOfPPadicComplex p m}

theorem rootOfPPadicComplex_int (m : ℕ) : IsIntegral (completedMaxUnramified p) (rootOfPPadicComplex p m) :=
  (isAlgebraic_completedMaxUnramified_coe _).isIntegral

instance adjoinRootOfP_fd (m : ℕ) : FiniteDimensional (completedMaxUnramified p) (adjoinRootOfP p m) :=
  IntermediateField.adjoin.finiteDimensional (rootOfPPadicComplex_int m)

def padicComplexFixedField (τ : padicInertiaSubgroup p) : IntermediateField (completedMaxUnramified p) ℂ_[p] :=
  Subfield.toIntermediateField
    (RingHom.eqLocusField (galoisExtendCompletion (τ : padicAbsGaloisGroup p)) (RingHom.id ℂ_[p]))
    (fun x => by
      show galoisExtendCompletion (τ : padicAbsGaloisGroup p) (x : ℂ_[p]) = (x : ℂ_[p])
      rw [← padicAbsGalois_smul_def, ← padicAbsGalois_subgroup_smul_def]
      exact completedMaxUnramified_fix τ x x.2)

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB
