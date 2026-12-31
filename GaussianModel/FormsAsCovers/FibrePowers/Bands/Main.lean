import GaussianModel.FormsAsCovers.FibrePowers.Bands.Units
import GaussianModel.FormsAsCovers.FibrePowers.Bands.PositivePart
import GaussianModel.Foundations.Zeros.Main
import GaussianModel.Foundations.Motives.GaloisCurves.ArithmeticCurve
import GaussianModel.MaassForms.TwoLegs.Reciprocity.Fibres.Hypotheses
import GaussianModel.MaassForms.TwoLegs.FixedLeg.ConstantOnOrbits
noncomputable section
namespace FormsAsCovers.Powers.Bands
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Rules Filter Topology MeasureTheory Grand
variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} (R : Realisation N L')
  {θ θ' : Z → ℝ} {δ ε : ℝ}

local notation "𝔽" => CoverField.of N

variable (N) in
theorem exists_realisation_rich : ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (R : Realisation N L'), (consts R.curve).Rich := by
  obtain ⟨L', _, _, _, R, s⟩ := Maass.Legs.ReciprocityClassField.Fibres.exists_swaps N
  exact ⟨L', _, _, _, R, R.curve.C.ample.packing, s.mono le_rfl fun _ _ _ => R.curve.alg_of_const⟩

theorem exists_spectrum : ∃ S : Zeros.Spectrum Z, S.Gives R.curve.square.energy := by
  obtain ⟨⟨C, box⟩, primes⟩ := Motives.GaloisCurveConstruction.arithmetic R
  obtain ⟨κ, k⟩ := Cross.exists_crosses R.curve.square
  exact (Cross.exists_solved k ⟨|C| + 1, primes.mono fun p h prime => let ⟨v, ℓ, n, l, e⟩ := h prime; ⟨ℓ, n, e, fun j q => by
    simpa using (Cross.orbits_point (R.curve.place v) l).le_atom k (fun _ => l) l.pos q (Cross.weight_of_quadratic (C := R.curve.square) box _)⟩⟩).imp fun _ h => h.gives

abbrev profiles : Submodule ℝ (Z → ℝ) := balanced R.curve.square

variable {R}

theorem Eqn.Cuts.change {e : Eqn R.curve} (h : e.Cuts θ δ) (i : Integrable θ) (i' : Integrable θ') (l : δ + ∫ z, |(θ' - θ) z| ≤ ε) : e.Cuts θ' ε := fun z z' => by
  filter_upwards [h z z', Curve.fine] with y h f
  refine ⟨h.1.mono (le_trans (le_add_of_nonneg_right (by positivity)) l), (h.2.graph f (integrable_carry i ..) (integrable_carry i' ..)).mono ?_⟩
  have e : ∫ σ, |carry z z' θ' σ - carry z z' θ σ| = Z.exp z * ∫ z, |(θ' - θ) z| :=
    .trans (by simp [mass, carry_apply, ← mul_sub, abs_of_pos (Z.exp_pos z)]) (mass_carry (θ := fun z => |(θ' - θ) z|) z z')
  rw [e, ← mul_add]; exact mul_le_mul_of_nonneg_left l (Z.exp_pos z).le

theorem Eqn.IsFor.change {e : Eqn R.curve} (h : e.IsFor θ δ) (i : Integrable θ (both Z)) (i' : Integrable θ' (both Z)) (l : δ + size (θ' - θ) ≤ ε) : e.IsFor θ' ε :=
  have a := integrable_of_both i; have b := integrable_of_both i'; have s := le_size (i'.sub i)
  ⟨h.1.change a.1 b.1 (by linarith [s.1]), h.2.change a.2.2 b.2.2 (by rw [← adj_sub]; linarith [s.2])⟩

theorem Eqn.IsFor.mono {e : Eqn R.curve} (h : e.IsFor θ δ) (l : δ ≤ ε) : e.IsFor θ ε := ⟨h.1.mono l, h.2.mono l⟩

theorem exists_eqns (rich : (consts R.curve).Rich) : ∃ e : ℕ × ℕ → Eqn R.curve, ∀ θ ∈ profiles R, ∃ s, ∀ n : ℕ, ∃ j,
    (e j).IsFor θ (1 / (n + 1)) ∧ max (e j).degree (e j).swap.degree ≤ s := by
  obtain ⟨a, b, m, dense⟩ := exists_dense_matched R.curve.square
  choose e c c' d d' using fun j : ℕ × ℕ => (m j.1).1.null.exists_eqn (m j.1).2.1.null rich (m j.1).2.2.1 (m j.1).2.2.2 (ε := 1 / (j.2 + 1) / 3) (by positivity)
  refine ⟨e, ?_⟩
  rintro _ ⟨θ, θ', h, rfl⟩
  refine ⟨max (mass θ + 4) (comass θ + 4), fun n => ?_⟩
  obtain ⟨j, l, l'⟩ := dense h (1 / (n + 1) / 3) (by positivity)
  have i := h.1.integrable; have i' := h.2.1.integrable; have k := (m j).1.integrable; have k' := (m j).2.1.integrable
  have one : 1 / (n + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
  have near := mass_le_add_size i k
  refine ⟨(j, n), Eqn.IsFor.change ⟨c _, c' _⟩ (k.sub k') (i.sub i') ?_, max_le_max ((d _).trans (by linarith)) ((d' _).trans (by linarith))⟩
  have s := size_add_le (i.sub k) (i'.sub k').neg
  rw [show size (-(θ' - b j)) = size (θ' - b j) by simp only [size, Pi.neg_apply, abs_neg], show θ - a j + -(θ' - b j) = θ - θ' - (a j - b j) by abel] at s
  linarith

instance instNeBotCopyCopiesExt : R.ext.copies.NeBot := R.ext.neBot_copies R.keeps R.swaps
end FormsAsCovers.Powers.Bands
