import GaussianModel.FormsAsCovers.Boundary.LowerBound.QuarterRotation
import GaussianModel.FormsAsCovers.Boundary.LowerBound.ReesTheorem
import GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.AdelicInvariance
import GaussianModel.FormsAsCovers.ShtukaGraph.FarCycleOverGraph

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 Grand.Chain Grand.Limit FormsAsCovers.Graph Filter Topology NumberField Module MeasureTheory
open Tube (Stays duration coords view position)
open Bars (Whole Long)
open scoped Matrix
variable {n : ℕ} {c : Chain n}

theorem exists_basis (F : Type) [Field F] [NumberField F] [IsGauss F] : ∃ (i : 𝓞 F) (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)),
    finrank ℚ F ≤ 2 ∧ ∀ a, (ω a = 1 ∨ ω a = i) ∧ i * ω a = (a.rev - a : ℤ) • ω a.rev := by
  obtain h | h := IsGauss.out F
  · have e := Rat.ringOfIntegersEquiv.symm.trans (RingOfIntegers.mapRingEquiv (.ofBijective _ (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h)))
    rw [h]; exact ⟨0, (Basis.singleton _ ℤ).map e.toAddEquiv.toIntLinearEquiv, by simp⟩
  have z := IsCyclotomicExtension.zeta_spec 4 ℚ F
  have sq := (z.toInteger_isPrimitiveRoot.pow (a := 2) (b := 2) (by simp) rfl).eq_neg_one_of_two_right
  rw [show finrank ℚ F = 2 from IsCyclotomicExtension.Rat.finrank 4 F]
  exact ⟨z.toInteger, z.integralPowerBasis.basis.reindex (finCongr (z.integralPowerBasis_dim.trans (by decide))), by simp [← pow_two, sq]⟩

variable [HasField n] [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))]

variable (n) in
structure Square extends Mates n where
  mat : GL (Fin n) ℚ
  block (i j : Fin n) : ((restrictionIndexEquiv n).symm i).1 ≠ ((restrictionIndexEquiv n).symm j).1 → mat.1 i j = 0
  mate (k : Fin (frank n)) (a : Fin (fdeg n)) : σ (restrictionIndexEquiv n (k, a)) = restrictionIndexEquiv n (k, a.rev)
  two : fdeg n ≤ 2
  root : Fld n
  conj : toMates.turn * (ratGL mat).1 = (ratGL mat).1 * multIn n 𝔸 root
  span : Submodule.span ℚ {1, root} = ⊤
  int : ∃ U : GL (Fin n) ℤ, ratGL ((coords n).mat⁻¹ * mat⁻¹) = Matrix.GeneralLinearGroup.map (Int.castRingHom 𝔸) U

omit [IsGauss (Fld n)] [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem val_restrictionIndexEquiv (k a) : (restrictionIndexEquiv n (k, a)).1 = a + fdeg n * k := by simp [restrictionIndexEquiv]

instance : Nonempty (Square n) := by
  obtain ⟨i, ω, two, h⟩ : ∃ (i : 𝓞 (Fld n)) (ω : Basis (Fin (fdeg n)) ℤ _), fdeg n ≤ 2 ∧ _ := exists_basis (Fld n)
  obtain ⟨w, ew, rw⟩ : ∃ w : Basis (Fin (fdeg n)) ℚ (Fld n), (∀ a, w a = ω a) ∧ ∀ (x : 𝓞 (Fld n)) a, w.repr x a = ω.repr x a :=
    ⟨ω.localizationLocalization ℚ (nonZeroDivisors ℤ) _, by simp, by simp⟩
  let b := (Pi.basis fun _ : Fin (frank n) => w).reindex ((Equiv.sigmaEquivProd _ _).trans (restrictionIndexEquiv n))
  obtain ⟨m, em⟩ : ∃ m : GL (Fin n) ℚ, ∀ x k a, (m.1 *ᵥ restrictionCoordinates n x) (restrictionIndexEquiv n (k, a)) = w.repr (x k) a :=
    ⟨⟨_, _, b.toMatrix_mul_toMatrix_flip (restrictionBasis n), (restrictionBasis n).toMatrix_mul_toMatrix_flip b⟩, fun x k a => by
      rw [restrictionCoordinates, Basis.equivFun_apply, Basis.toMatrix_mulVec_repr]; simp [b]⟩
  let M : Mates n := ⟨fun j => restrictionIndexEquiv n (((restrictionIndexEquiv n).symm j).map id Fin.rev), by simp [Prod.map], (restrictionIndexEquiv n).surjective.forall.2 fun ⟨k, a⟩ => by simp [val_restrictionIndexEquiv]; omega, by
    simp only [(restrictionIndexEquiv n).surjective.forall, Prod.forall]; simp [Fin.ext_iff]
    exact two.lt_or_eq.imp (by omega) (by omega)⟩
  have mate (k a) : M.σ (restrictionIndexEquiv n (k, a)) = restrictionIndexEquiv n (k, a.rev) := by simp [M]
  refine ⟨M, m, (restrictionIndexEquiv n).surjective.forall₂.2 fun p q ne => ?_, mate, two, i, ?_, top_unique (w.span_eq.ge.trans (Submodule.span_mono ?_)), ?_⟩
  · have := em (restrictionBasis n (restrictionIndexEquiv n q)) p.1 p.2
    rw [restrictionCoordinates_restrictionBasis] at this; simp_all
  · have turn (x a) : w.repr (i * x) a = (a - a.rev : ℤ) * w.repr x a.rev := LinearMap.congr_fun (w.ext (f₁ := w.coord a ∘ₗ .mulLeft ℚ i.val) (f₂ := ((a - a.rev : ℤ) : ℚ) • w.coord a.rev) fun b => by
      change w.repr (i * w b) a = _ * w.repr (w b) _
      rw [ew, show (i * ω b : Fld n) = (i * ω b : 𝓞 (Fld n)) from rfl, rw, rw, (h b).2, map_zsmul]
      by_cases e : b = a.rev <;> simp [e, Fin.rev_eq_iff, -Fin.val_rev]) x
    suffices ∀ x, (M.turn * (ratGL m).1) *ᵥ rat (restrictionCoordinates n x) = ((ratGL m).1 * multIn n 𝔸 i) *ᵥ rat (restrictionCoordinates n x) from Matrix.ext_of_mulVec_single fun j => by
      convert this (restrictionBasis n j) using 2 <;> ext1 <;> simp [Pi.single_apply]
    have mul (t) : multIn n 𝔸 i *ᵥ rat t = rat (mult n i *ᵥ t) := funext fun j => by
      simp only [Matrix.mulVec, dotProduct, rat_apply, multIn_apply, map_sum, map_mul]
    refine fun x => funext ((restrictionIndexEquiv n).surjective.forall.2 fun ⟨k, a⟩ => ?_)
    simp only [← Matrix.mulVec_mulVec, mul, rationalGL_mulVec, mult_restrictionCoordinates, M.turn_mulVec, mate, rat_apply, em, Pi.smul_apply, smul_eq_mul, turn, map_mul, map_intCast, val_restrictionIndexEquiv]
    simp
  · rintro _ ⟨a, rfl⟩; obtain e | e := (h a).1 <;> simp [ew, e]
  let K : (Fin n → ℤ) ≃ₗ[ℤ] Fin n → ℤ := (coords n).vec.symm.toIntLinearEquiv.trans ((Pi.basis fun _ : Fin (frank n) => ω).reindex ((Equiv.sigmaEquivProd _ _).trans (restrictionIndexEquiv n))).equivFun
  obtain ⟨U, u⟩ : IsUnit (LinearMap.toMatrix' K.1) := Matrix.mulVec_surjective_iff_isUnit.1 fun v => ⟨K.symm v, by simp⟩
  have key (v : Fin n → ℤ) (j) : ((m * (coords n).mat).1 *ᵥ (v ·)) j = (U.1 *ᵥ v) j := by
    obtain ⟨v, rfl⟩ := (coords n).vec.surjective v
    obtain ⟨⟨k, a⟩, rfl⟩ := (restrictionIndexEquiv n).surjective j
    rw [Units.val_mul, ← Matrix.mulVec_mulVec, (coords n).mat_vec, em, rw, u, LinearMap.toMatrix'_mulVec]; simp [K]
  refine ⟨U⁻¹, ?_⟩
  rw [← mul_inv_rev, map_inv, map_inv, inv_inj]
  exact Matrix.GeneralLinearGroup.ext fun j k => (congrArg (algebraMap ℚ 𝔸) (by simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using key (Pi.single k 1) j)).trans (map_intCast _ (U.1 j k))

namespace Square
variable (Q : Square n) {h : GL (Fin n) 𝔸}
omit [IsGauss (Fld n)]

theorem linear (comm : Commute h.1 Q.turn) : (ratGL Q.mat)⁻¹ * h * ratGL Q.mat ∈ linearGL n := by
  refine mem_linearIn.2 fun a => Commute.eq ?_
  have s : SemiconjBy (ratGL Q.mat).1 (multIn n 𝔸 Q.root) Q.turn := Q.conj.symm
  have m : a ∈ Submodule.span ℚ {1, Q.root} := Q.span.ge Submodule.mem_top
  obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 m
  rw [map_add, map_smul, map_smul, map_one]
  exact ((Commute.one_right _).smul_right x).add_right (Commute.smul_right ((s.units_inv_symm_left.mul_left comm).mul_left s) y)

end Square

variable (P : Type) [PairPlaces n P] [NeZero n]

end FormsAsCovers.Boundary.Lower
