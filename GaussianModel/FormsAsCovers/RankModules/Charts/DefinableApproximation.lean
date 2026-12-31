import GaussianModel.FormsAsCovers.RankModules.Charts.Basic
import GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.ImageRanks

noncomputable section
namespace FormsAsCovers.Labels.Chart
open CategoryTheory Limits RamanujanBound GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Hall.Angles Filter Topology
open FormsAsCovers.Tuples.Stable (exc_img_eq_exc_pre exc_img_img_le)

section
variable {D : Type*} [Category D] [Preadditive D] {A B N : D} {L : Lin} (Φ : Chart N L)

@[simp] theorem sub_zero : Φ.sub (0 : B ⟶ N) = ⊥ := by
  simpa [show Φ.op (0 : N ⟶ N) = 0 from Φ.op.map_zero] using Φ.sub_comp (0 : B ⟶ N) 0

theorem sub_le {f : A ⟶ N} {g : B ⟶ N} (v : A ⟶ B) (e : v ≫ g = f) : Φ.sub f ≤ Φ.sub g := e ▸ Φ.sub_comp_le v g

theorem sub_desc [HasBinaryBiproduct A B] (f : A ⟶ N) (g : B ⟶ N) : Φ.sub (biprod.desc f g) = Φ.sub f ⊔ Φ.sub g := by
  refine le_antisymm ?_ (sup_le (Φ.sub_le biprod.inl (by simp)) (Φ.sub_le biprod.inr (by simp)))
  rw [biprod.desc_eq]; exact (Φ.sub_add_le ..).trans (sup_le_sup (Φ.sub_comp_le ..) (Φ.sub_comp_le ..))

variable [Ranked L]

theorem continuous_img (a : Op L) : Continuous (img a) :=
  (LipschitzWith.mk_one fun _ _ => add_le_add (exc_img_img_le a ..) (exc_img_img_le a ..)).continuous

end

variable {L : Lin} [Ranked L] {I : Type} {𝒱 : Filter I}

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {N : D} {A B Q : I → D}

theorem r_pullback (F : RankFn D) {A P Q : D} {f : A ⟶ N} {h : N ⟶ Q} {p : P ⟶ A} (t : IsTri p (f ≫ h)) :
    F.r (p ≫ f) = F.r f - F.r (f ≫ h) := by
  have a := F.frobenius p f h
  rw [t.zero, F.zero] at a
  linarith [F.sylvester p f, F.exact t]

theorem Bdd.const (B : D) : Bdd σ fun _ : I => B := ⟨_, fun _ => le_rfl⟩

theorem Bdd.ext₂ (t : ∀ i, IsExt (A i) (B i) (Q i)) : Bdd σ A → Bdd σ Q → Bdd σ B :=
  fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, fun i => (σ.isNorm.le_add (t i)).trans (add_le_add (a i) (b i))⟩

theorem bdd_shift : Bdd σ (fun i => (A i)⟦(1 : ℤ)⟧) ↔ Bdd σ A := by simp only [Bdd, σ.isNorm.shift_one]

theorem Bdd.ext₃ (t : ∀ i, IsExt (A i) (B i) (Q i)) (a : Bdd σ A) (b : Bdd σ B) : Bdd σ Q := .ext₂ (t · |>.rot) b (bdd_shift.2 a)

theorem Bdd.ext₁ (t : ∀ i, IsExt (A i) (B i) (Q i)) (b : Bdd σ B) (q : Bdd σ Q) : Bdd σ A := bdd_shift.1 (.ext₃ (t · |>.rot) b q)

variable [𝒱.NeBot] (Φ : LimChart N L σ 𝒱)

theorem lim_pullback (a : Bdd σ A) (b : Bdd σ B) (f : ∀ i, A i ⟶ N) {g : ∀ i, B i ⟶ N} {h : ∀ i, N ⟶ Q i} (t : ∀ i, IsTri (g i) (h i)) :
    (∃ (P : I → D) (p : ∀ i, P i ⟶ A i), Bdd σ P ∧ (∀ i, IsTri (p i) (f i ≫ h i)) ∧ Φ.sub (fun i => p i ≫ f i) = Φ.sub f ⊓ Φ.sub g) ∧
      Tendsto (fun i => (σ.rankFn 0).r (f i ≫ h i) / σ.rk 0 N) 𝒱 (𝓝 (exc (Φ.sub f) (Φ.sub g))) := by
  choose P p k using fun i => IsTri.cocone (f i ≫ h i)
  have c : Bdd σ P := .ext₁ (k · |>.isExt) a (.ext₃ (t · |>.isExt) b (.const N))
  have l : Φ.sub (fun i => p i ≫ f i) ≤ Φ.sub f ⊓ Φ.sub g :=
    le_inf (Φ.sub_le fun i => ⟨_, rfl⟩) (Φ.sub_le fun i => (t i).lift _ (by simpa using (k i).zero))
  have e := (Φ.tendsto a f).sub (Φ.tendsto c fun i => p i ≫ f i)
  simp only [r_pullback _ (k _), ← sub_div, sub_sub_cancel] at e
  have s := le_of_tendsto_of_tendsto' (e.add (Φ.tendsto b g))
    (Φ.tendsto (.ext₂ (fun _ => .biprod ..) a b) fun i => biprod.desc (f i) (g i)) fun i => by
      have x := (σ.rankFn 0).frobenius biprod.inr (biprod.desc (f i) (g i)) (h i)
      have y := (σ.rankFn 0).right biprod.inl (biprod.desc (f i) (g i) ≫ h i)
      simp only [biprod.inr_desc, biprod.inr_desc_assoc, biprod.inl_desc_assoc, (t i).zero, RankFn.zero] at x y
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by simp)
  rw [Φ.sub_desc] at s
  have q := eq_of_le_of_rk_le l (by linarith [rk_sup_add_inf (Φ.sub f) (Φ.sub g)])
  exact ⟨⟨P, p, c, k, q⟩, by rwa [excess_eq_rank_sub_rank_inf₂, ← q]⟩

variable {𝔽 : Formulas N} {X Y : L.Sub Unit}
set_option linter.unusedSectionVars false

variable (𝔽) in
def images : Set (L.Sub Unit) :=
  {X | ∃ (B : I → D) (f : ∀ i, B i ⟶ N), Bdd σ B ∧ (∀ i, 𝔽.Mem (f i)) ∧ Φ.sub f = X}

theorem sup_mem : X ∈ images Φ 𝔽 → Y ∈ images Φ 𝔽 → X ⊔ Y ∈ images Φ 𝔽 := by
  rintro ⟨A, f, a, m, rfl⟩ ⟨B, g, b, n, rfl⟩
  exact ⟨_, _, .ext₂ (fun _ => .biprod ..) a b, fun i => 𝔽.sum (m i) (n i), Φ.sub_desc f g⟩

end FormsAsCovers.Labels.Chart
