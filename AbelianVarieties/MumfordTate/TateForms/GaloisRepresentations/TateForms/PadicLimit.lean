import AbelianVarieties.MumfordTate.TateForms.Lattices.PadicSpan.ShortVectorInBox

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem isPrimitiveRoot_expTwoPiI_one_div {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (ee (1 / N)) N := by
  have := Complex.isPrimitiveRoot_exp N hN
  convert this using 1
  unfold ee
  congr 1
  push_cast
  ring

theorem character_eq_of_apply_rootOfUnity (X : GalRep K n) {N : ℕ} (hN : N ≠ 0) (γ : ℂ ≃ₐ[K] ℂ) {m : ℕ}
    (h : γ (ee (1 / N)) = ee (1 / N) ^ m) : (m : ZMod N) = X.χ N γ := by
  haveI : NeZero N := ⟨hN⟩
  rw [X.χ_spec N hN] at h
  have hp := isPrimitiveRoot_expTwoPiI_one_div hN
  have h2 : (X.χ N γ).val ≡ m [MOD N] := by
    have := (hp.isOfFinOrder hN).pow_eq_pow_iff_modEq.1 h
    rwa [← hp.eq_orderOf] at this
  rw [← (ZMod.natCast_eq_natCast_iff _ _ _).2 h2, ZMod.natCast_zmod_val]

theorem castHom_character_of_dvd (X : GalRep K n) {M N : ℕ} (h : M ∣ N) (hN : N ≠ 0) (γ : ℂ ≃ₐ[K] ℂ) :
    ZMod.castHom h (ZMod M) (X.χ N γ) = X.χ M γ := by
  haveI : NeZero N := ⟨hN⟩
  obtain ⟨d, hd⟩ := id h
  have hM : M ≠ 0 := by rintro rfl; simp at hd; exact hN hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd; exact hN hd
  have e : ee (1 / M) = ee (1 / N) ^ d := by
    unfold ee
    rw [← Complex.exp_nat_mul, hd]
    congr 1
    have : (M : ℂ) ≠ 0 := by exact_mod_cast hM
    have : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
    push_cast
    field_simp
  rw [← character_eq_of_apply_rootOfUnity X hM γ (m := (X.χ N γ).val)]
  · simp
  · rw [e, map_pow, X.χ_spec N hN, ← pow_mul, ← pow_mul, mul_comm]

theorem toZModPow_cyclotomicCharacter₂ (X : GalRep K n) (l : ℕ) [hl : Fact l.Prime] (γ : ℂ ≃ₐ[K] ℂ) (ν : ℕ) :
    PadicInt.toZModPow ν ((cyclotomicCharacter ℂ l γ.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l])
      = X.χ (l ^ ν) γ := by
  have hN : l ^ ν ≠ 0 := pow_ne_zero _ hl.out.ne_zero
  haveI : NeZero (l ^ ν) := ⟨hN⟩
  have := cyclotomicCharacter.spec l (n := ν) γ.toRingEquiv _ (isPrimitiveRoot_expTwoPiI_one_div hN).pow_eq_one
  rw [← character_eq_of_apply_rootOfUnity X hN γ this, ZMod.natCast_zmod_val]

theorem exists_padicInt_of_compatible_sequence (l : ℕ) [hl : Fact l.Prime] (x : ∀ ν, ZMod (l ^ ν))
    (h : ∀ ν, ZMod.castHom (pow_dvd_pow l (Nat.le_succ ν)) (ZMod (l ^ ν)) (x (ν + 1)) = x ν) :
    ∃ z : ℤ_[l], ∀ ν, PadicInt.toZModPow ν z = x ν := by
  haveI : ∀ ν, NeZero (l ^ ν) := fun ν => ⟨pow_ne_zero _ hl.out.ne_zero⟩
  have hi : ∀ i, (l : ℤ) ^ i ∣ ((x (i + 1)).val : ℤ) - (x i).val := by
    intro i
    rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ← h i]
    simp
  refine ⟨_, fun ν => (PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub
    (fun i => ((x i).val : ℤ)) l hi ν).trans ?_⟩
  simp

theorem exists_limit (X : GalRep K n) (l : ℕ) [Fact l.Prime] (γ) :
    ∃ R : Matrix (Fin n) (Fin n) ℤ_[l], ∀ ν, R.map (PadicInt.toZModPow ν) = X.r (l ^ ν) γ := by
  have hl : l.Prime := Fact.out
  have : ∀ i j, ∃ z : ℤ_[l], ∀ ν, PadicInt.toZModPow ν z = X.r (l ^ ν) γ i j := fun i j =>
    exists_padicInt_of_compatible_sequence l _ fun ν => congrFun (congrFun (X.rep_castHom_compatible (pow_dvd_pow l (Nat.le_succ ν))
      (pow_ne_zero _ hl.ne_zero) γ) i) j
  choose R hR using this
  exact ⟨Matrix.of R, fun ν => by ext i j; exact hR i j ν⟩

end MumfordTateTateForms
