import GaussianModel.MaassForms.Line.Sites.Discs

noncomputable section
namespace Maass.Line.Quadratic
open Adelic Filter Topology Matrix
attribute [-simp] Matrix.GeneralLinearGroup.fin_two_smul
variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] (F : Quadratic ℓ E) {R : Type*} [CommRing R]

def times (a : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R := !![a 0, -F.nm * a 1; a 1, a 0 - F.tr * a 1]

theorem commute_matrix_iff {t : Matrix (Fin 2) (Fin 2) R} : Commute t (F.matrix R) ↔ ∃ a, t = F.times a := by
  refine ⟨fun h => ⟨(t · 0), ?_⟩, fun ⟨a, e⟩ => ?_⟩
  · have a := congr($h.eq 0 0); have b := congr($h.eq 1 0)
    simp [Matrix.mul_apply, matrix, -cons_mul] at a b
    ext i j; fin_cases i <;> fin_cases j <;> simp [times] <;> grind
  · rw [e]; ext i j; fin_cases i <;> fin_cases j <;> simp [times, matrix] <;> ring

theorem commute_of_commute {s t : Matrix (Fin 2) (Fin 2) R} (h : Commute s (F.matrix R)) (k : Commute t (F.matrix R)) : Commute s t := by
  obtain ⟨a, rfl⟩ := F.commute_matrix_iff.1 h
  obtain ⟨b, rfl⟩ := F.commute_matrix_iff.1 k
  ext i j; fin_cases i <;> fin_cases j <;> simp [times] <;> ring

@[simp] theorem times_mulVec_one (a : Fin 2 → R) : F.times a *ᵥ ![1, 0] = a := by ext i; fin_cases i <;> simp [times]
theorem map_matrix {S : Type*} [CommRing S] (φ : R →+* S) : (F.matrix R).map φ = F.matrix S := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matrix]

theorem pos_times [CharZero E] (a b) : F.pos (F.times a *ᵥ b) = F.pos a * F.pos b := by
  simp [pos_apply, times, mulVec, dotProduct]; linear_combination (-a 1 * b 1 : E) * F.root

theorem commute_ideles {s t} (h : s ∈ F.ideles) (k : t ∈ F.ideles) : Commute s t := Units.ext (F.commute_of_commute h k)

theorem ratGL_mem_ideles {γ} : rationalAdelicGL γ ∈ F.ideles ↔ Commute γ.1 (F.matrix ℚ) := by
  rw [← commute_map_iff (f := (algebraMap ℚ (𝔸 ℓ)).mapMatrix) (Matrix.map_injective (RingHom.injective _)), RingHom.mapMatrix_apply _ (F.matrix _), map_matrix]; rfl

def circle : Subgroup (GL (Fin 2) ℚ) :=
  Subgroup.mk ⟨⟨{t | Commute t.1 (F.matrix _)}, .mul_left⟩, .one_left _⟩ Commute.units_inv_left ⊓ GeneralLinearGroup.det.ker

def Circle : Type := F.circle

instance : CommGroup F.Circle :=
  { (inferInstance : Group F.circle) with mul_comm f g := Subtype.ext (Units.ext (F.commute_of_commute f.2.1 g.2.1)) }
instance : TopologicalSpace F.Circle := ⊥
instance : DiscreteTopology F.Circle := ⟨rfl⟩
instance : DecidableEq F.Circle := Classical.decEq _

variable {F}

def Circle.rat : F.Circle →* GL (Fin 2) ℚ := F.circle.subtype
def Circle.idele : F.Circle →* GL (Fin 2) (𝔸 ℓ) := rationalAdelicGL.comp Circle.rat

instance : Countable F.Circle := Function.Injective.countable (β := Fin 2 → Fin 2 → ℚ) (f := fun f : F.Circle => f.rat.1) fun _ _ h => Subtype.ext (Units.ext h)
instance : DistribMulAction F.Circle (Plane ℓ) := .compHom _ Circle.idele
instance : SMul F.Circle (Plane ℓ) := (inferInstance : DistribMulAction F.Circle (Plane ℓ)).toSMul
instance : DistribMulAction F.Circle (Fin 2 → ℚ) := .compHom _ Circle.rat
instance : SMul F.Circle (Fin 2 → ℚ) := (inferInstance : DistribMulAction F.Circle (Fin 2 → ℚ)).toSMul
instance : ContinuousSMul F.Circle (Plane ℓ) := ⟨((continuous_of_discreteTopology (f := Circle.idele)).comp continuous_fst).smul continuous_snd⟩

namespace Circle
variable (f : F.Circle) {r : ℤ} {a : Fin 2 → ℚ}

theorem smul_def (u : Plane ℓ) : f • u = f.idele • u := rfl
theorem smul_site (a : Fin 2 → ℚ) : f • a = f.rat.1 *ᵥ a := rfl
theorem addr_smul (a) : addr ℓ (f • a) = f • addr ℓ a := addr_mulVec _ _
theorem idele_mem : f.idele ∈ F.ideles := F.ratGL_mem_ideles.2 f.2.1
theorem det_idele : f.idele.1.det = 1 := (RingHom.map_det ..).symm.trans ((congrArg _ (congrArg Units.val f.2.2)).trans (map_one _))

theorem idele_smul_comm {t} (h : t ∈ F.ideles) (u : Plane ℓ) : t • f • u = f • t • u := by
  simp only [smul_def, smul_smul, (F.commute_ideles h f.idele_mem).eq]

theorem coe_rat : f.rat.1 = F.times (f • ![1, 0]) := by
  obtain ⟨a, (e : f.rat.1 = _)⟩ := F.commute_matrix_iff.1 f.2.1
  rw [smul_site, e, times_mulVec_one]

theorem ext {f g : F.Circle} (h : f • (![1, 0] : Fin 2 → ℚ) = g • ![1, 0]) : f = g := Subtype.ext (Units.ext (f.coe_rat.trans (h ▸ g.coe_rat.symm)))

instance : FaithfulSMul F.Circle (Plane ℓ) := ⟨fun h => ext (addr_injective (ℓ := ℓ) (by rw [addr_smul, addr_smul, h]))⟩

variable [CharZero E]

def mult : F.Circle →* E where
  toFun f := F.pos (f • ![1, 0])
  map_one' := by rw [one_smul]; simp [pos_apply]
  map_mul' f g := by rw [mul_smul, smul_site f, coe_rat, pos_times]

theorem pos_smul (a) : F.pos (f • a) = f.mult * F.pos a := by rw [smul_site, coe_rat, pos_times]; rfl

@[simp] theorem norm_mult : ‖f.mult‖ = 1 := by
  have (f : F.Circle) : ‖f⁻¹.mult‖ ≤ ‖f.mult‖ := by
    obtain ⟨a, (e : f.rat.1 = _)⟩ := F.commute_matrix_iff.1 f.2.1
    change ‖F.pos (f.rat⁻¹.1 *ᵥ _)‖ ≤ ‖F.pos (f.rat.1 *ᵥ _)‖
    rw [coe_units_inv, inv_def, show f.rat.1.det = 1 from congrArg Units.val f.2.2, e, times_mulVec_one, norm_pos, norm_pos]
    have : ‖(a 0 - F.tr * a 1 : ℚ_[ℓ])‖ ≤ max ‖(a 0 : ℚ_[ℓ])‖ ‖(a 1 : ℚ_[ℓ])‖ := by
      grw [sub_eq_add_neg, Padic.nonarchimedean, norm_neg, norm_mul, Padic.norm_int_le_one, one_mul]
    exact max_le (by simpa [times, -Padic.eq_padicNorm] using this) (by simp [times, -Padic.eq_padicNorm])
  have := (this f).antisymm (by simpa using this f⁻¹)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [sq]; nth_rw 1 [← this]; rw [← norm_mul, ← map_mul]; simp)

@[simp] theorem smul_mem_disc : f • a ∈ disc ℓ r ↔ a ∈ disc ℓ r := by simp [← F.norm_pos_le, pos_smul]

end Circle
end Maass.Line.Quadratic
