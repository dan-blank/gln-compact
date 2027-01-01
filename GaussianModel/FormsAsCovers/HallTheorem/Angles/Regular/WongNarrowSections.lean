import GaussianModel.FormsAsCovers.HallTheorem.Angles.Subobjects.SumIntersectionRanks

noncomputable section

namespace FormsAsCovers.Hall.Angles.Regular

open CategoryTheory Limits RamanujanBound ZeroObject Filter Topology

section

variable {D D' : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D] [Category D'] [Preadditive D'] [HasZeroObject D']
  [HasBinaryBiproducts D'] {X Y A B A' B' : D}

def pow (X : D) : ℕ → D
  | 0 => 0
  | n + 1 => pow X n ⊞ X

def powAdd (X : D) (m : ℕ) : ∀ n, pow X m ⊞ pow X n ≅ pow X (m + n)
  | 0 => (isoBiprodZero (isZero_zero D)).symm
  | n + 1 => (biprod.associator ..).symm ≪≫ biprod.mapIso (powAdd X m n) (.refl _)

def powMul {m : ℕ} (e : Y ≅ pow X m) : ∀ n, pow Y n ≅ pow X (m * n)
  | 0 => .refl _
  | n + 1 => biprod.mapIso (powMul e n) e ≪≫ powAdd ..

def powMap (T : D ⥤ D') [T.Additive] (X : D) : ∀ n, T.obj (pow X n) ≅ pow (T.obj X) n
  | 0 => T.mapZeroObject
  | n + 1 => have := preservesBinaryBiproducts_of_preservesBiproducts T; T.mapBiprod .. ≪≫ biprod.mapIso (powMap T X n) (.refl _)

abbrev block (x : A ⟶ B) (y : A ⟶ B') (x' : A' ⟶ B') : A ⊞ A' ⟶ B ⊞ B' := biprod.desc (biprod.lift x y) (x' ≫ biprod.inr)

end

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {X Y A B A' B' N N' : D} {μ : D → ℝ} {F : RankFn D} {e s : ℝ} {K K' : ℕ}

theorem pow_le (z : μ 0 = 0) (h : ∀ A B, μ (A ⊞ B) ≤ μ A + μ B) (X : D) : ∀ n, μ (pow X n) ≤ n * μ X
  | 0 => by simp [pow, z]
  | n + 1 => (h ..).trans (by push_cast; linarith [pow_le z h X n])

theorem norm_pow (h : IsNorm μ) (X : D) (n) : μ (pow X n) ≤ n * μ X := pow_le (h.zero (isZero_zero D)) (fun A B => h.le_add (.biprod A B)) X n

theorem dim_pow (F : RankFn D) (X : D) : ∀ n, F.dim (pow X n) = n * F.dim X
  | 0 => by simpa [pow] using F.dim_zero (isZero_zero D)
  | n + 1 => by rw [pow, F.dim_biprod, dim_pow F X n]; push_cast; ring

variable (F e) in
structure Tight where
  P {A B : D} : (A ⟶ B) → ℕ → Prop
  zero : P (0 : (0 : D) ⟶ 0) 0
  block {A B A' B' : D} {x : A ⟶ B} {x' : A' ⟶ B'} {K K' : ℕ} (y : A ⟶ B') : P x K → P x' K' → P (block x y x') (K + K') ∧ F.r (block x y x') ≤ F.r x + F.r x' + (K + K') * e

def Tight.FactorsThroughTightKernel (t : Tight F e) (μ : D → ℝ) (s : ℝ) (K : ℕ) (v : N ⟶ Y) : Prop :=
  μ N ≤ K * s ∧ ∃ (A B : D) (x : A ⟶ B) (k : N ⟶ A) (p : _), t.P x K ∧ k ≫ x = 0 ∧ k ≫ p = v

namespace Tight.FactorsThroughTightKernel

variable {t : Tight F e} {v : N ⟶ Y} (norm : IsNorm μ)

theorem comp (h : t.FactorsThroughTightKernel μ s K v) (f : Y ⟶ X) : t.FactorsThroughTightKernel μ s K (v ≫ f) :=
  let ⟨l, _, _, x, k, p, a, b, c⟩ := h; ⟨l, _, _, x, k, p ≫ f, a, b, by simp [← c]⟩

include norm

theorem zero : t.FactorsThroughTightKernel μ s 0 (0 : 0 ⟶ Y) := ⟨by simp [norm.zero (isZero_zero D)], _, _, _, 0, 0, t.zero, by simp, by simp⟩

theorem desc {v' : N' ⟶ Y} : t.FactorsThroughTightKernel μ s K v → t.FactorsThroughTightKernel μ s K' v' → t.FactorsThroughTightKernel μ s (K + K') (biprod.desc v v')
  | ⟨l, _, _, _, k, p, a, b, c⟩, ⟨l', _, _, _, k', p', a', b', c'⟩ => ⟨by push_cast; linarith [norm.le_add (.biprod N N')], _, _, _, biprod.map k k',
    biprod.desc p p', (t.block 0 a a').1, by ext <;> simp [b, b'], by ext <;> simpa⟩

theorem power (h : t.FactorsThroughTightKernel μ s K v) : ∀ b, ∃ (M : D) (w : M ⟶ pow Y b), t.FactorsThroughTightKernel μ s (K * b) w ∧ b * F.r v ≤ F.r w
  | 0 => ⟨_, _, zero norm, by simp⟩
  | b + 1 => show ∃ (M : D) (w : M ⟶ pow Y b ⊞ Y), t.FactorsThroughTightKernel μ s (K * b + K) w ∧ (b + 1 : ℕ) * F.r v ≤ F.r w by
    obtain ⟨_, w, c, l⟩ := power h b
    refine ⟨_, _, (c.comp biprod.inl).desc norm (h.comp biprod.inr), ?_⟩
    have := F.frobenius biprod.inl (biprod.desc (w ≫ biprod.inl) (v ≫ biprod.inr)) biprod.snd
    have x : F.r w ≤ F.r (w ≫ (biprod.inl : _ ⟶ _ ⊞ Y)) := F.le_of_left biprod.fst
    have y : F.r v ≤ F.r (biprod.desc (w ≫ biprod.inl) (v ≫ biprod.inr) ≫ biprod.snd) := F.le_of_right biprod.inr
    simp at this; push_cast; linarith

theorem pull (h : t.FactorsThroughTightKernel μ s K v) {x : X ⟶ Y} (tight : t.P x 1) (size : μ X + μ Y ≤ s) :
    ∃ (M : D) (w : M ⟶ X), t.FactorsThroughTightKernel μ s (K + 1) w ∧ F.dim X - F.r x + F.r v - (K + 1) * e ≤ F.r w := by
  obtain ⟨l, A, B, y, k, p, a, b, rfl⟩ := h
  obtain ⟨M, m, T⟩ := IsTri.cocone (biprod.desc (k ≫ p) x)
  obtain ⟨P, le⟩ := t.block p a tight
  have e : biprod.map k (𝟙 X) ≫ Regular.block y p x = biprod.desc (k ≫ p) x ≫ biprod.inr := by ext <;> simp [b]
  refine ⟨M, m ≫ biprod.snd, ⟨by push_cast; linarith [norm.le₁ T.isExt, norm.le_add (.biprod N X)], _, _, _, m ≫ biprod.map k (𝟙 X), biprod.snd, P,
    by rw [Category.assoc, e, T.zero_assoc, zero_comp], by simp⟩, ?_⟩
  have h₁ := F.frobenius (biprod.map k (𝟙 X)) (Regular.block y p x) biprod.fst
  rw [reassoc_of% e, e, biprod.inr_fst, comp_zero, F.zero] at h₁
  have h₂ : F.r y ≤ F.r (Regular.block y p x ≫ biprod.fst) := F.le_of_right biprod.inl
  have h₃ : F.r (biprod.desc (k ≫ p) x) ≤ F.r (biprod.desc (k ≫ p) x ≫ (biprod.inr : _ ⟶ B ⊞ Y)) := F.le_of_left biprod.snd
  have h₄ := F.frobenius biprod.inl (biprod.lift (biprod.desc (k ≫ p) x) biprod.snd) biprod.snd
  have h₅ : F.r (k ≫ p) ≤ F.r (biprod.inl ≫ biprod.lift (biprod.desc (k ≫ p) x) biprod.snd) := F.le_of_left biprod.fst
  have h₆ : F.r (𝟙 X) ≤ F.r (biprod.snd : N ⊞ X ⟶ X) := F.le_of_right biprod.inr
  rw [F.lift T] at h₄; simp at h₄ h₆ le; linarith

end Tight.FactorsThroughTightKernel

def Grows (F : RankFn D) (μ : D → ℝ) (T : D ⥤ D) : Prop :=
  ∀ δ > 0, ∃ k, ∀ ⦃N X⦄ (g : N ⟶ X), ∃ (y : Fin k → (X ⟶ T.obj X)) (M : D) (f : M ⟶ X),
    F.r g ≤ F.r f + δ * μ N ∧ F.r (T.map f) ≤ F.r (biproduct.desc (g ≫ y ·))

end FormsAsCovers.Hall.Angles.Regular
