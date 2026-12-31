import GaussianModel.Ramanujan.Descent.CutContinuity

noncomputable section
namespace FormsAsCovers.Blur.Letters
open CategoryTheory Limits Real Set MeasureTheory RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Lines RamanujanBound.Descent ZeroObject
open scoped ENNReal

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {A B C A' B' C' : D}

theorem nonempty_iso {P Q : D → Prop} (perp : ∀ {A V}, P A → Q V → Perp A V) (shift : ∀ {V}, Q V → Q (V⟦(-1 : ℤ)⟧)) (t : IsExt A B C)
    (t' : IsExt A' B C') (a : P A) (c : Q C) (a' : P A') (c' : Q C') : Nonempty (A ≅ A') := by
  obtain ⟨f, _, t⟩ := t
  obtain ⟨f', _, t'⟩ := t'
  obtain ⟨u, e⟩ := t'.lift f (perp a c' _)
  obtain ⟨v, e'⟩ := t.lift f' (perp a' c _)
  exact ⟨u, v, t.cancel_left (perp a (shift c)) (by simp [e, e']), t'.cancel_left (perp a' (shift c')) (by simp [e, e'])⟩

variable [IsTriangulated D] (σ : Stability D)

def high (E : D) : ℝ := ∫ θ in Ioi (π / 2 + 1 / 10), σ.rk θ E

theorem high_nonneg (A : D) : 0 ≤ high σ A := integral_nonneg fun _ => σ.rk_nonneg ..

theorem high_le_mass (A : D) : high σ A ≤ 2 * σ.mass A :=
  (setIntegral_le_integral (σ.integrable_rk A) (.of_forall fun _ => σ.rk_nonneg ..)).trans (σ.integral_rk A).le

theorem high_biprod (A B : D) : high σ (A ⊞ B) = high σ A + high σ B := by
  simp only [high, σ.rk_biprod]; exact integral_add (σ.integrable_rk A).integrableOn (σ.integrable_rk B).integrableOn

theorem high_le (t : IsExt A B C) : high σ B ≤ high σ A + high σ C := high_biprod σ A C ▸
  integral_mono (σ.integrable_rk _).integrableOn (σ.integrable_rk _).integrableOn fun θ => (σ.rk_le₂ t θ).trans (σ.rk_biprod ..).ge

theorem abs_high_sub_le (t : IsExt A B C) : |high σ A - high σ B| ≤ 2 * σ.mass C := abs_le.2
  ⟨by linarith [high_le σ t, high_le_mass σ C], by linarith [high_le σ t.inv, high_le_mass σ (C⟦(-1 : ℤ)⟧), σ.isNorm.shift C (-1)]⟩

theorem high_eq_zero (h : σ.below (1 / 10) A) : high σ A = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun _ l => σ.rk_of_below h (by linarith [mem_Ioi.1 l])

theorem mass_hi_le_high (A : D) : (1 - cos (1 / 10)) * σ.mass (σ.hi (1 / 5) A) ≤ high σ A := by
  have := two_le_pi
  refine le_trans (le_of_eq ?_) ((σ.le_setIntegral_rk (E := σ.hi (1 / 5) A) (a := -(π / 2)) (b := 1 / 10 - π / 2) le_rfl (by linarith) (by linarith)
    ((σ.ae_of_above (σ.above_hi ..)).mono fun t l θ m => mem_Ioi.2 (by linarith [m.1]))).trans
    (integral_mono (σ.integrable_rk _).integrableOn (σ.integrable_rk _).integrableOn fun θ => σ.rk_hi_le ..))
  rw [sin_sub_pi_div_two, sin_neg, sin_pi_div_two]; ring

def κ : ℝ := 1 + 2 / (1 - cos (1 / 10)) ^ 2

theorem one_le_κ : 1 ≤ κ := le_add_of_nonneg_right (by positivity)

theorem mass_le_high (t : IsExt A B C) (a : σ.below (31 / 10) A) (c : σ.above (3 / 10) C) : σ.mass C ≤ κ * high σ B := by
  have := pi_gt_three
  have p : 0 < 1 - cos (1 / 10) := sub_pos.2 ((cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) (by simp)).trans_eq cos_zero)
  have l := σ.mass_hi_ext t.rot (w := 1 / 10) (a := 1 / 5) (b := 3 / 10) ⟨by simp, by linarith⟩
  rw [σ.mass_iso c.hiIso, σ.mass_hi_eq_zero.2 (a.shift (θ := 1 / 5) 1)] at l
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (high_nonneg σ B))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mass_hi_le_high σ B]

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {s : Scale r} {X Y Z : 𝔸.Large R} {L L' : (lines r).Mod R} {η : ℝ}

variable (s X) in
def IsTrunc (L : (lines r).Mod R) : Prop := ∃ V, IsExt L.obj ((𝔸.U R).obj X) V ∧ BoxCohomologyVanishesAbove s.far 0 L.obj ∧ BoxCohomologyVanishesBelow s.far 1 V

variable (s X) in
def trunc : (lines r).Mod R := @Classical.epsilon _ ⟨0⟩ (IsTrunc s X)

variable (s X) in
def irreg : ℝ := high (s.lines R) (trunc s X)

theorem isTrunc (t : Descent.Tame s X) : IsTrunc s X (trunc s X) :=
  have ⟨L, V, _, _, t, le, ge, _⟩ := exists_sections s t.neg t.fin
  Classical.epsilon_spec (p := IsTrunc s X) ⟨L, V, t.isExt, le, ge⟩

def IsTrunc.iso (h : IsTrunc s X L) : trunc s X ≅ L := ObjectProperty.isoMk _ <| Nonempty.some <| by
  obtain ⟨_, t, a, c⟩ := Classical.epsilon_spec (p := IsTrunc s X) ⟨L, h⟩
  obtain ⟨_, t', a', c'⟩ := h
  exact nonempty_iso (P := BoxCohomologyVanishesAbove s.far 0) (Q := BoxCohomologyVanishesBelow s.far 1) (fun a c => a.perp c one_pos)
    (fun c a m n l => (cohomologyLength_shift₂ ..).trans (c a m _ (by omega))) t t' a c a' c'

end FormsAsCovers.Blur.Letters
