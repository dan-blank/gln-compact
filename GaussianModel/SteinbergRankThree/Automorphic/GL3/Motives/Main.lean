import GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.MotivicExtension
import GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodesDefs

noncomputable section
namespace SteinbergRankThree.Full
open GaussianFoundations GaussianFoundations.Integers Filter Topology RayClassTheory MeasureTheory Automorphic Automorphic.Tower
open GaussianFoundations.Ideles (DegOne)
open GaussianFoundations.Motives.Conductors (slice slice_univ)
open GaussianFoundations.SlidingFunctions.Consequences (Lift)
open Maass.Legs hiding Splits

variable {L L' : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] [World L'] [Sheaves L'] [Places L'] {Θ : Integers.Theta L} {Y Z : Flow}
  {K : Cover Θ Y} {𝒢 : Lift Y} {F : Type} [Field F] [NumberField F] {div : Place F → L.Div}

namespace Carries
variable (c : Carries K 𝒢)
include c

theorem ae_slice (R : Realisation K L') {d} {f : Y → ℂ} (h : IsChar d f) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ j > 0, ∀ᵐ z ∂slice R.curve.κTotal p j, f z = f (𝒢.frob p ^ j) := by
  obtain ⟨ρ, k, u, e⟩ := id h
  let σ : Y →ₜ* Matrix.unitaryGroup (Fin d) ℂ := ⟨ρ.codRestrict _ u, k.subtype_mk _⟩
  obtain ⟨V, n, small⟩ : Galois.NoSmallSubgroups (Matrix.unitaryGroup (Fin d) ℂ) := Motives.Local.noSmall_unitary
  obtain ⟨Z, π, lie, ker⟩ := exists_lie_hom ((map_continuous σ).tendsto' 1 1 (map_one _) n)
  have le := (Subgroup.map_eq_bot_iff _).1 (small ((π : Y →* Z).ker.map σ.1) (Set.image_subset_iff.2 ker))
  obtain ⟨Fr, conj, ae⟩ := exists_frobenius R π lie
  filter_upwards [ae, exists_of_likely (K.exists_period.and (conj.and (c.isConj π lie)))] with p ae ⟨_, ⟨u, per, pos⟩, a, b⟩ j l
  filter_upwards [ae j l] with z k
  obtain ⟨g, k⟩ := (show Function.Surjective π from π.surjective').exists.1 (isConj_iff.1 ((((b u per pos).trans (a u per pos).symm).pow j).trans k))
  rw [← h.map_conj (_ ^ j) g, ← e, ← e]
  have : π z = π (g * 𝒢.frob p ^ j * g⁻¹) := by simpa using k.symm
  exact congrArg (·.1.trace) (σ.1.eq_iff.2 (le ((π : Y →* Z).eq_iff.1 this)))

variable {M : Cover Θ (.prod Motives.GalQ)} (true : Motives.TrueFrobenius M) (le : M.field ≤ K.field)
include true le

omit c in
theorem exists_terms (R : Realisation K L') {G : Subgroup Y} (o : IsOpen (G : Set Y)) : ∃ W : LGroup G G.index, (∀ z, W.pos z = Y.pos z) ∧
    ∀ {p j : ℕ}, p.Prime → 0 < j → (ae (slice R.curve.κTotal p j)).NeBot ∧
      ∀ {d f a}, IsChar d f → (∀ᵐ z ∂slice R.curve.κTotal p j, ind f z = a) → W.terms f (Real.log (p ^ j : ℕ)) = a := by
  have := Zeros.riemann Main.riemann
  have A := Crossings.arith (Motives.GaloisCurveConstruction.arithmetic R)
  obtain ⟨_, r⟩ := Motives.GaloisCurveConstruction.exists_restricts K M le
  obtain ⟨S, H⟩ := (Motives.GaloisCurveConstruction.matches_of_true R true r).setting R.curve.crosses_total
  obtain ⟨W, posW, terms⟩ := exists_lGroup H.crosses H.gives H.integral G o
  refine ⟨W, posW, fun hp pos => ?_⟩
  have mass := slice_univ A.solved.choose_spec.full hp pos
  refine ⟨ae_neBot.2 (Measure.measure_univ_ne_zero.1 (by simp [mass, hp.log_pos])), fun c e =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hp.log_pos.ne') ?_⟩
  rw [terms c hp pos, integral_congr_ae e, integral_const, Measure.real, mass, ENNReal.toReal_ofReal hp.log_pos.le]; rfl

end Carries

end SteinbergRankThree.Full
