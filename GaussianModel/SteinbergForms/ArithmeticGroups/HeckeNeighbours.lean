import GaussianModel.SteinbergForms.ArithmeticGroups.HoweMoore.SecondMoment
import GaussianModel.SteinbergForms.ArithmeticGroups.Places.Commuting
import Mathlib.LinearAlgebra.Vandermonde

namespace SteinbergForms

open NumberField Filter Topology Matrix MeasureTheory Howe
open GaussianFoundations.Ideles (Place realIdele inorm_realIdele eventually_norm_nat)
open IsLattice (Periodic prob)
open scoped MatrixGroups Pointwise

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B]

theorem commute_central (z : FullAdeleRingˣ) (g : (Full B)ˣ) : Commute (central z) g := Units.ext (Algebra.commutes ..)

theorem Full.cocompact_central : ∃ C : Set (Full B)ˣ, IsCompact C ∧ ∀ g, ∃ z δ, Alg.unitOf FullAdeleRing δ * (g * central z) ∈ C := by
  refine cocompact_units.imp fun C h => ⟨h.1, fun g => ⟨Units.map (Away.proj ∅).toMonoidHom (realIdele F ((modulus g).log / n)), h.2 _ ?_⟩⟩
  have e z : Away.idele (Units.map (Away.proj (K := F) ∅).toMonoidHom z) = z := Units.ext (by simp [Away.val_idele, FullAdeleRing.idem])
  rw [map_mul, modulus_central_eq, e, inorm_realIdele, ← Real.exp_nat_mul, mul_neg, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n_ne_zero), Real.exp_neg,
    Real.exp_log (modulus_pos g), mul_inv_cancel₀ (modulus_pos g).ne']

namespace Howe
variable {U : Set (Full B)ˣ}

def near (U : Set (Full B)ˣ) (g h : (Full B)ˣ) : Set (NormOneGroup B FullAdeleRing) := {x | ∃ δ, unitReducedNorm (g⁻¹ * Alg.unitOf FullAdeleRing δ * h) = 1 ∧ g⁻¹ * Alg.unitOf FullAdeleRing δ * (x.1 * h) ∈ U}

theorem isOpen_near (o : IsOpen U) (g h) : IsOpen (near U g h) := by
  rw [near, Set.ofPred_exists]
  exact isOpen_iUnion fun δ => isOpen_const.and (o.preimage (by fun_prop))

theorem periodic_near (g h) : Periodic (NormOneGroup.of FullAdeleRing) (· ∈ near U g h) := by
  have k γ x : x ∈ near U g h → NormOneGroup.of FullAdeleRing γ * x ∈ near U g h := fun ⟨δ, a, b⟩ =>
    ⟨δ * γ.1⁻¹, by simpa [show unitReducedNorm (Alg.unitOf FullAdeleRing γ.1) = 1 from G.unitReducedNorm_eq_one (NormOneGroup.of FullAdeleRing γ)] using a, by simpa [mul_assoc] using b⟩
  exact fun γ x => propext ⟨fun h => by simpa using k γ⁻¹ _ h, k γ x⟩

theorem exists_le_near (o : IsOpen U) (one : 1 ∈ U) : ∃ c > 0, ∀ g h, h * g⁻¹ ∈ Tilde B FullAdeleRing → c ≤ (prob (NormOneGroup.of FullAdeleRing)).real (near U g h) := by
  obtain ⟨C, c, red⟩ := Full.cocompact_central (B := B)
  obtain ⟨K, k, co⟩ := IsLattice.cocompact (d := NormOneGroup.of (B := B) FullAdeleRing)
  have (y : NormOneGroup B FullAdeleRing) : ∀ᶠ x in 𝓝 y, ∀ g ∈ C, g⁻¹ * (x * y⁻¹).1 * g ∈ U :=
    c.eventually_forall_of_forall_eventually fun g _ => ContinuousAt.eventually_mem (by fun_prop) (o.mem_nhds (by simpa))
  obtain ⟨T, -, sub⟩ := k.elim_nhds_subcover _ fun y _ => this y
  refine ⟨(T.card + 1)⁻¹, by positivity, fun g h mem => ?_⟩
  obtain ⟨δ', w, e⟩ := mem_Gt.1 mem
  obtain rfl := mul_eq_of_eq_mul_inv e
  obtain ⟨z, δ, mem⟩ := red g
  let η := Alg.unitOf FullAdeleRing (δ * δ'⁻¹)
  let a y := G.conj η⁻¹ (y⁻¹ * (G.conj (Alg.unitOf FullAdeleRing δ) w)⁻¹)
  have cover x : ∃ y ∈ T, x * a y ∈ near U g (Alg.unitOf FullAdeleRing δ' * w * g) := by
    obtain ⟨γ, p⟩ := co (G.conj η x)
    obtain ⟨y, t, p⟩ := Set.mem_iUnion₂.1 (sub p)
    refine ⟨y, t, δ⁻¹ * γ * δ * δ'⁻¹, by simp [show unitReducedNorm (Alg.unitOf FullAdeleRing γ.1) = 1 from G.unitReducedNorm_eq_one (NormOneGroup.of FullAdeleRing γ), mul_assoc], ?_⟩
    convert p _ mem using 1
    refine ((commute_central z _).inv_mul_cancel.symm).trans ?_
    simp only [a, η, Subgroup.coe_mul, G.val_conj, Subgroup.coe_inv, Γ.val_normOneGroup_of]
    simp [mul_assoc]
  have meas := (isOpen_near o g (Alg.unitOf FullAdeleRing δ' * w * g)).measurableSet
  have per := periodic_indicator (periodic_near (U := U) g (Alg.unitOf FullAdeleRing δ' * w * g))
  generalize near U g _ = Z at *
  have i y := ((bdd_indicator meas).comp (measurable_mul_const (a y))).integrable (μ := prob (NormOneGroup.of FullAdeleRing))
  have := integral_mono (integrable_const 1) (integrable_finsetSum T fun y _ => i y) fun x => by
    obtain ⟨y, t, p⟩ := cover x
    exact (Set.indicator_of_mem p 1).ge.trans
      (Finset.single_le_sum (f := fun y => Z.indicator (1 : NormOneGroup B FullAdeleRing → ℝ) (x * a y)) (fun _ _ => Set.indicator_apply_nonneg fun _ => zero_le_one) t)
  rw [integral_finsetSum T fun y _ => i y, Finset.sum_congr rfl fun y _ => per.integral_mul_right (a y)] at this
  rw [integral_indicator_one meas, integral_const, probReal_univ, one_smul, Finset.sum_const, nsmul_eq_mul] at this
  rw [inv_le_iff_one_le_mul₀ (Nat.cast_add_one_pos _)]
  linarith [measureReal_nonneg (μ := prob (NormOneGroup.of FullAdeleRing)) (s := Z)]

end Howe

end SteinbergForms
