import ArtinConjecture.AllFields.Lifts.Classicality.Control.Weight
noncomputable section
open CategoryTheory NumberField Filter Topology ArtinAllFieldsProofs.P3_11
open scoped Classical Pointwise
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.GaloisLifts.TameLevel.TameControl
open Top Top.InductionDescent₂ Classicality₂ Classicality₂.ClassicalControl
open ArtinAllFieldsLemmas.TriangularLevelData (IsCongruentOneModPrimePower exists_ldu_of_congruent_one glue conj_diag contract eq_offDiagScaling_of_components conj_up conj_low off_place p_ne norm_p)
open ArtinAllFieldsLemmas.SchwartzCongruenceSubgroups (lowerUnitriangular)
section
variable {K : Type} [Field K] [NumberField K] {p N b : ℕ} {v w : Pl K} {S : Finset (Pl K)} {P : Pl K → Prop} {g : GLa K N}

theorem diag_conj_mem_principal {x} (m : x ∈ principalCongruenceSubgroup₁₁ N b w) {t : Fin N → (Fv K w)ˣ} (h : ∀ i j, x.1 i j ≠ 0 → ‖(t i).1‖ ≤ ‖(t j).1‖) : Loc.diag t * x * (Loc.diag t)⁻¹ ∈ principalCongruenceSubgroup₁₁ N b w := by
  simp only [mem_principalCongruenceSubgroup_iff₃, IsCongruentOneModPrimePower, ball_iff, ← map_inv, Units.val_mul, val_diag, Matrix.mul_diagonal, Matrix.diagonal_mul] at m ⊢
  intro i j
  specialize m i j
  rw [mul_right_comm]
  split_ifs at m ⊢ with e
  · simpa [e] using m
  by_cases z : x.1 i j = 0
  · simp [z]
  rw [mem_closedBall_zero_iff] at m ⊢
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa [mul_inv_le_iff₀] using h i j z)).trans m

variable (N b w) in
def big : Subgroup (GL (Fin N) (Fv K w)) := .ofDiv {x | ∃ t : Fin N → (Fv K w)ˣ, (∀ i, ‖(t i).1‖ = 1) ∧ x * Loc.diag t ∈ principalCongruenceSubgroup₁₁ N b w} ⟨1, 1, by simp, by simp⟩
  fun x ⟨s, hs, a⟩ y ⟨t, ht, c⟩ => ⟨t⁻¹ * s, by simp [hs, ht], by
    convert mul_mem a (diag_conj_mem_principal (inv_mem c) (t := s⁻¹ * t) (by simp [hs, ht])) using 1
    simp [mul_assoc]⟩

theorem principal_le_big : principalCongruenceSubgroup₁₁ N b w ≤ big N b w := fun _ m => ⟨1, by simp, by simpa⟩

theorem diag_max {t : Fin N → (Fv K w)ˣ} : Loc.diag t ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N) ↔ ∀ i, ‖(t i).1‖ = 1 := by
  rw [integralGL_eq_maxCompact, Loc.mem_maxCompact, ← map_inv, val_diag, val_diag]
  exact forall_congr' fun i => ⟨fun h => le_antisymm_iff.2 (by simpa [inv_le_one₀] using h i), fun h j => by obtain rfl | ne := eq_or_ne i j <;> simp [*]⟩

theorem big_le : big N b w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin N) := fun _ ⟨_, h, m⟩ => (mul_mem_cancel_right (diag_max.2 h)).1 (exists_ldu_of_congruent_one b.succ_pos (residueChar_mem_asIdeal₂ w) (mem_principalCongruenceSubgroup_iff₃.1 m)).1

theorem diag_big {t : Fin N → (Fv K w)ˣ} : Loc.diag t ∈ big N b w ↔ ∀ i, ‖(t i).1‖ = 1 := ⟨fun m => diag_max.1 (big_le m), fun h => ⟨t⁻¹, by simpa, by simp⟩⟩

theorem isOpen_principal₂ : IsOpen (principalCongruenceSubgroup₁₁ N b w : Set (GL (Fin N) (Fv K w))) := lev_on (Finset.mem_singleton_self w) ▸ (isLev.1 w).1

theorem diag_conj_mem_upU_iff (t : Fin N → (Fv K w)ˣ) (x) : Loc.diag t * x * (Loc.diag t)⁻¹ ∈ upU ↔ x ∈ upU := by simpa only [mem_upperUnipotent_iff₂] using conj_diag _ x _ (val_diag t)

theorem exists_ldu_of_mem_principal {x} (m : x ∈ principalCongruenceSubgroup₁₁ N b w) : ∃ L ∈ lowerUnitriangular _ N ⊓ principalCongruenceSubgroup₁₁ N b w, ∃ D ∈ Loc.diag.range ⊓ principalCongruenceSubgroup₁₁ N b w, ∃ U ∈ upU ⊓ principalCongruenceSubgroup₁₁ N b w, x = L * D * U :=
  let ⟨L, D, U, e, l0, l1, lI, dd, dI, u0, u1, uI⟩ := (exists_ldu_of_congruent_one b.succ_pos (residueChar_mem_asIdeal₂ w) (mem_principalCongruenceSubgroup_iff₃.1 m)).2
  ⟨L, ⟨⟨l0, l1⟩, mem_principalCongruenceSubgroup_iff₃.2 lI⟩, D, ⟨mem_diag.2 dd, mem_principalCongruenceSubgroup_iff₃.2 dI⟩, U, ⟨mem_upperUnipotent_iff₂.2 ⟨u0, u1⟩, mem_principalCongruenceSubgroup_iff₃.2 uI⟩, e⟩

theorem exists_ldu_decomposition_of_mem_big {x} (m : x ∈ big N b w) : ∃ L ∈ lowerUnitriangular _ N ⊓ principalCongruenceSubgroup₁₁ N b w, ∃ D ∈ Loc.diag.range ⊓ big N b w, ∃ U ∈ upU ⊓ principalCongruenceSubgroup₁₁ N b w, x = L * D * U := by
  obtain ⟨t, h, m⟩ := m
  obtain ⟨L, l, D, d, U, u, e⟩ := exists_ldu_of_mem_principal m
  exact ⟨L, l, D * Loc.diag t⁻¹, mul_mem ⟨d.1, principal_le_big d.2⟩ ⟨⟨_, rfl⟩, diag_big.2 (by simpa)⟩, _, ⟨(diag_conj_mem_upU_iff t U).2 u.1, diag_conj_mem_principal u.2 (by simp [h])⟩, by simp [eq_mul_inv_of_mul_eq e, mul_assoc]⟩

section
variable (p N b S P)
def grp (w : Pl K) : Subgroup (GL (Fin N) (Fv K w)) := if (p : 𝓞 K) ∈ w.asIdeal then principalCongruenceSubgroup₁₁ N b w else big N b w
def lev' (w : Pl K) : Subgroup (GL (Fin N) (Fv K w)) := if w ∈ S then grp p N b w else SymplecticTransfer.IntegralGLSubgroup w (Fin N)
def Lev' : Subgroup (GLa K N) := ArithmeticGroupCohomology.prodGL (lev' p N b S)
def Off' : Subgroup (GLa K N) := split N P (fun _ => ⊥) (lev' p N b S)
end

theorem grp_wild (h : (p : 𝓞 K) ∈ w.asIdeal) : grp p N b w = principalCongruenceSubgroup₁₁ N b w := if_pos h
theorem mem_Lev' : g ∈ Lev' p N b S ↔ ∀ w, localComponentGL w g ∈ lev' p N b S w := Subgroup.mem_iInf
theorem lev_on' (h : w ∈ S) : lev' p N b S w = grp p N b w := if_pos h
end

variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {O : Type} [CommRing O] {N b p : ℕ} [Fact p.Prime] {S : Finset (Pl K)}

theorem isJt' (g : GLa K N) : g ∈ Off' p N b S (Wild p) ↔ IntegralWeightHeckeData.IsInTameLevel p (lev' p N b S) g := mem_split

variable (le : ∀ w, Wild p w → w ∈ S)
include le

theorem mem_tameLevel_iff_isJ (g : GLa K N) : g ∈ Lev' p N b S ↔ GLIwahoriLevelData.IsInCongruenceLevel p (b + 1) (lev' p N b S) g := by
  have on {w} (h : Wild p w) : localComponentGL w g ∈ lev' p N b S w ↔ ArtinAllFieldsLemmas.TriangularLevelData.IsCongruentOneModPrimePower p (b + 1) w (localComponentGL w g).1 := by rw [lev_on' (le w h), grp_wild h, mem_principalCongruenceSubgroup_iff₃, residueChar_eq_of_mem h]
  exact mem_Lev'.trans (forall_congr' fun w => ⟨fun m => ⟨fun h => (on h).1 m, fun _ => m⟩, fun m => (em _).elim (fun h => (on h).2 (m.1 h)) m.2⟩)

variable {ι : O →+* ℂ} (inj : Function.Injective ι) {k : (K →+* ℂ) → Fin N → ℤ} {ext : (K →+* ℂ) → Σ w : Pl K, Fv K w →+* ℂ} (e1 : ∀ τ, Wild p (ext τ).1)
  (e3 : ∀ τ, ∀ y ∈ (ext τ).1.adicCompletionIntegers K, ∃ o, ι o = (ext τ).2 y)
include inj e1 e3

end ArtinAllFields.GaloisLifts.TameLevel.TameControl
