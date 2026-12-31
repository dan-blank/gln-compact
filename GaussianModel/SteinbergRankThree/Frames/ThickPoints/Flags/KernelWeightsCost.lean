import GaussianModel.SteinbergRankThree.Frames.ThickPoints.Flags.MinimiserFlag
import GaussianModel.SteinbergRankThree.Frames.JetShadows.ConstantMaps

noncomputable section

namespace SteinbergRankThree.Flags
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Jets

variable {Ω : Lin} [Tensor Ω] [Complete Ω]

structure Cost (k F K : SubField Ω) where
  toFun : ∀ {ι : Type} [Finite ι], Ω.Sub ι → Ω.Sub ι → ℝ
  source : k ≤ F
  kernel : k ≤ K
  le_add {ι : Type} [Finite ι] {A B Y Z : Ω.Sub ι} : K A → K B → F Y → F Z → toFun Y A ≤ exc Y Z + toFun Z B + exc B A
  sup_add_inf {ι : Type} [Finite ι] {A B Y Z : Ω.Sub ι} : K A → K B → F Y → F Z → toFun (Y ⊔ Z) (A ⊔ B) + toFun (Y ⊓ Z) (A ⊓ B) ≤ toFun Y A + toFun Z B
  const_left {ι : Type} [Finite ι] {A Y : Ω.Sub ι} : K A → k Y → toFun Y A = exc Y A
  const_right {ι : Type} [Finite ι] {A Y : Ω.Sub ι} : k A → F Y → toFun Y A = exc Y A
  perm_eq {ι : Type} [Finite ι] {A Y : Ω.Sub ι} : K A → F Y → ∀ g, toFun (perm g Y) (perm g A) = toFun Y A
  relImage_le {ι κ : Type} [Finite ι] [Finite κ] {Θ : Ω.Sub (ι ⊕ κ)} {A Y} : k Θ → K A → F Y → toFun (Θ.relImage Y) (Θ.relImage A) ≤ toFun Y A

variable {ι κ : Type} [Finite ι] [Finite κ] {k F K : SubField Ω} {A B X Y Z : Ω.Sub ι} {Q : Ω.Sub Unit} {σ τ : ℝ} {U : Set Site}

instance : CoeFun (Cost k F K) fun _ => ∀ {ι : Type} [Finite ι], Ω.Sub ι → Ω.Sub ι → ℝ := ⟨@Cost.toFun _ _ _ _ _ _⟩

def excess (k : SubField Ω) : Cost k k ⊤ where
  toFun := exc
  source := le_rfl
  kernel := le_top
  le_add _ _ _ _ := by grw [← excess_triangle₄, ← excess_triangle₄]
  sup_add_inf {_ _ A B Y Z} _ _ _ _ := by
    simp only [exc]; rw [sup_sup_sup_comm]
    linarith [rk_sup_add_inf A B, rk_sup_add_inf (Y ⊔ A) (Z ⊔ B),
      rk_mono (a := Y ⊓ Z ⊔ A ⊓ B) (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))]
  const_left _ _ := rfl
  const_right _ _ := rfl
  perm_eq := by simp
  relImage_le _ _ _ := by grw [GaussianFoundations.exc_relImage_le₂, excess_self₃, zero_add]

namespace Cost
variable (w : Cost k F K)

def shade (τ : ℝ) (A : Ω.Sub ι) : Ω.Sub ι := flag F (w · A) ⊤ τ

variable (a : K A)
include a

theorem isWeight : IsWeight F (w · A) :=
  ⟨by simp [w.const_left a (Class.bot _)], fun y z => by simpa [add_comm] using w.le_add a a y z, fun y z => by simpa using w.sup_add_inf a a y z⟩

theorem mono (b : K B) (y : F Y) (z : F Z) (l : Y ≤ Z) (m : B ≤ A) : w Y A ≤ w Z B := by simpa [excess_eq_zero₂.2 l, excess_eq_zero₂.2 m] using w.le_add a b y z

theorem preimage {f : Ω.Map κ ι} {Y} (c : k f.graph) (y : F Y) : w Y (f.preimage A) = w (f.image Y) A := by
  have p := Class.HasMap.preimage (w.kernel c) a
  have z := Class.HasMap.image (w.source c) y
  refine le_antisymm ((w.mono p p y (Class.HasMap.preimage (w.source c) z) (f.gc.le_u_l Y) le_rfl).trans ?_)
    ((w.mono a (Class.HasMap.image (w.kernel c) p) z z le_rfl (f.gc.l_u_le A)).trans (w.relImage_le c p y))
  simpa [Lin.Map.preimage] using w.relImage_le (Class.relSymm _ c) a z

theorem mem (τ) : F (w.shade τ A) := (w.isWeight a).mem ..
theorem max (y : F Y) (τ) : τ * rk Y - w Y A ≤ τ * rk (w.shade τ A) - w (w.shade τ A) A := (w.isWeight a).max y le_top τ
theorem le_shade (y : F Y) (h : τ * rk (w.shade τ A) - w (w.shade τ A) A ≤ τ * rk Y - w Y A) : Y ≤ w.shade τ A := (w.isWeight a).le_flag y le_top h
theorem monotone : Monotone (w.shade · A) := (w.isWeight a).monotone _
theorem tendsto (τ) : Tendsto (w.shade · A) (𝓝[≥] τ) (𝓝 (w.shade τ A)) := (w.isWeight a).tendsto ..
theorem of_neg (t : τ < 0) : w.shade τ A = ⊥ := (w.isWeight a).of_neg t
theorem of_one_le (t : 1 ≤ τ) : w.shade τ A = ⊤ := (w.isWeight a).of_one_le (Class.top _) t

theorem on (o : On U A) (τ) : On U (w.shade τ A) := by
  obtain ⟨U, s, u, o⟩ := On.exists_countable o
  exact On.mono ((w.isWeight a).on u (Class.top _) (fun g f Y y => by simpa only [On.fixed o f] using w.perm_eq a y g) τ) s

theorem shade_mono (b : K B) (l : A ≤ B) (t : σ ≤ τ) : w.shade σ A ≤ w.shade τ B :=
  (w.isWeight a).flag_le_flag (w.isWeight b) le_rfl t fun Y Z y z m _ => by
    have h := w.sup_add_inf a b z y
    rw [sup_eq_left.2 m, inf_eq_right.2 m, sup_eq_right.2 l, inf_eq_left.2 l] at h; linarith

theorem shade_le_const (c : k X) (l : A ≤ X) (t : τ < 1) : w.shade τ A ≤ X := by
  have y := w.mem a τ
  have x := w.source c
  have h := w.sup_add_inf a (w.kernel c) y x
  simp only [sup_eq_right.2 l, inf_eq_left.2 l, w.const_right c x, w.const_right c (Class.sup _ y x), excess_sup_self₁₀, excess_self₃] at h
  refine excess_eq_zero₂.1 (le_antisymm (le_of_mul_le_mul_left ?_ (sub_pos.2 t)) (exc_nonneg ..))
  rw [excess_eq_rank_sub_rank_inf₂] at h ⊢; linarith [w.max a (Class.inf _ y x) τ]

theorem integral_excess_top_weightShade : ∫ τ in 0..1, exc ⊤ (w.shade τ A) = exc ⊤ A := ((w.isWeight a).integral_excess_flag_eq (Class.top _)).trans (w.const_left a (Class.top _))

theorem integral_rk : ∫ τ in 0..1, rk (w.shade τ A) = rk A :=
  ((w.isWeight a).integral_rk (Class.top _)).trans (by simp [w.const_left a (Class.top _), exc])

theorem integral_excess_le (y : F Y) : ∫ τ in 0..1, exc Y (w.shade τ A) ≤ w Y A := (w.isWeight a).integral_excess_le y le_top

theorem integral_excess_weightShade_le (b : K B) : ∫ τ in 0..1, exc (w.shade τ A) (w.shade τ B) ≤ exc A B := by
  have s := Class.sup _ a b
  have i {A : Ω.Sub ι} (a : K A) := integrable_rk (w.monotone a) 0 1
  conv_rhs => rw [exc, ← w.integral_rk s, ← w.integral_rk b, ← intervalIntegral.integral_sub (i s) (i b)]
  exact intervalIntegral.integral_mono zero_le_one (integrable (w.monotone a) (w.monotone b) 0 1) ((i s).sub (i b)) fun τ =>
    sub_le_sub_right (rk_mono (sup_le (w.shade_mono a s le_sup_left le_rfl) (w.shade_mono b s le_sup_right le_rfl))) _

theorem shade_preimage_le {f : Ω.Map κ ι} (c : k f.graph) (τ) : w.shade τ (f.preimage A) ≤ f.preimage (w.shade τ A) := by
  have p := Class.HasMap.preimage (w.kernel c) a
  have y := w.mem p τ
  have z := w.mem a τ
  have m := Class.inf _ y (Class.HasMap.preimage (w.source c) z)
  have i := w.max p m τ
  generalize w.shade τ (f.preimage A) = Y at *
  have x := Class.HasMap.image (w.source c) y
  refine Lin.Map.image_le_iff.1 (le_sup_left.trans (w.le_shade a (Class.sup _ x z) ?_))
  have h := w.sup_add_inf a a x z
  have r := congr(τ * $(IsEnergyMinimisingPair.excess_preimage_eq_excess_image₃ f Y (w.shade τ A)))
  simp only [w.preimage a c y, w.preimage a c m, f.image_inf_preimage, sup_idem, inf_idem] at i h
  rw [excess_eq_rank_sub_rank_inf₂, exc] at r; linarith

theorem indep {Q : Ω.Sub κ} (i : Indep A Q) (τ) : Indep (w.shade τ A) Q := i.imp fun _ h => ⟨w.on a h.1 τ, h.2⟩

theorem shade_inf_pow (c : k Q) (i : Indep A Q) (t : τ < 1) : w.shade τ (A ⊓ Q.pow ι) = w.shade τ A ⊓ Q.pow ι := by
  have q : k (Q.pow ι) := Class.pow _ c
  have b := Class.inf _ a (w.kernel q)
  obtain n | n := lt_or_ge τ 0
  · simp [w.of_neg a n, w.of_neg b n]
  refine IsEnergyMinimisingPair.eq_of_integral (X := (w.shade · _)) (Y := fun τ => w.shade τ A ⊓ Q.pow ι) (w.monotone b) ((w.monotone a).inf monotone_const)
    (w.tendsto b τ) (fun τ t => le_inf (w.shade_mono b a inf_le_left le_rfl) (w.shade_le_const b q inf_le_right t.2)) ?_ ⟨n, t⟩
  simp [w.integral_rk b, w.integral_rk a, rk_inf_pow i, fun τ => rk_inf_pow (w.indep a i τ)]

end Cost

theorem isWeight_excess (F : SubField Ω) (A : Ω.Sub ι) : IsWeight F (exc · A) := (excess F).isWeight (A := A) trivial

end SteinbergRankThree.Flags
