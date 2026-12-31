import GaussianModel.FormsAsCovers.ShearedStability.RankBounds.TwistedQuotients
import GaussianModel.Ramanujan.Stability.Heart

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {σ : Stability D} {up : D ⥤ D} [up.CommShift ℤ] [up.IsTriangulated] {x y : ∀ E, E ⟶ up.obj E}
  {A B A' B' G J M S U Z : D} {β θ r r' : ℝ}

structure IsCentral (up : D ⥤ D) (x : ∀ E, E ⟶ up.obj E) : Prop where
  comm {A B : D} (f : A ⟶ B) : f ≫ x B = x A ≫ up.map f
  map (E : D) : up.map (x E) = x (up.obj E)
  shift (E : D) : ∃ e, (x E)⟦(1 : ℤ)⟧' ≫ e = x (E⟦(1 : ℤ)⟧)

structure IsPencil (up : D ⥤ D) (x y : ∀ E, E ⟶ up.obj E) : Prop where
  left : IsCentral up x
  right : IsCentral up y
  tri (E : D) : IsTri (biprod.lift (x E) (y E)) (biprod.desc (y (up.obj E)) (-x (up.obj E)))

def Meet (σ : Stability D) (r : ℝ) (A B : D) : Prop := ∃ U K K', IsExt A U K ∧ IsExt B U K' ∧ σ.mass K + σ.mass K' ≤ r

theorem Meet.mono (h : Meet σ r A B) (l : r ≤ r' := by linarith) : Meet σ r' A B := have ⟨U, K, K', a, b, m⟩ := h; ⟨U, K, K', a, b, m.trans l⟩

theorem Meet.of_iso (h : Meet σ r A B) (e : A ≅ A') (e' : B ≅ B') : Meet σ r A' B' :=
  have ⟨U, K, K', a, b, m⟩ := h; ⟨U, K, K', a.iso₁ e, b.iso₁ e', m⟩

theorem IsCentral.kills (h : IsCentral up x) (f : cone (x M) ⟶ J) : f ≫ x J ≫ x _ = 0 := by
  obtain ⟨d, t⟩ := tri_cone (x M)
  obtain ⟨k, e⟩ := IsTri.desc (f := toCone (x M)) (g := d) ⟨_, Pretriangulated.rot_of_distTriang _ t⟩ (f ≫ x J) (by
    rw [← Category.assoc, h.comm, ← h.map, ← up.map_comp, (tri_cone _).zero_assoc, zero_comp, up.map_zero])
  obtain ⟨s, w⟩ := h.shift M
  have z : d ≫ (x M)⟦(1 : ℤ)⟧' = 0 := Pretriangulated.comp_distTriang_mor_zero₃₁ _ t
  rw [← reassoc_of% e, h.comm k, ← w, Category.assoc, reassoc_of% z, zero_comp]

variable [IsTriangulated D]

theorem IsPencil.rk_le (h : IsPencil up x y) (t : σ.Lowers σ.toSlicing up.obj (β / 4)) (p : 0 ≤ β) (j : σ.above (-(π / 2) + β) J)
    (a : RankLE σ (x J ≫ x _) r) (b : RankLE σ (y J ≫ y _) r) : σ.rk 0 J ≤ 6 * r := by
  have pair {A θ s s'} {f : J ⟶ A} (k : σ.above θ A) (l : -(π / 2) + β / 2 ≤ θ) (a : RankLE σ (f ≫ x A) s) (b : RankLE σ (f ≫ y A) s') :
      RankLE σ f (s + s') := ((((a.comp biprod.inl).add (b.comp biprod.inr)).congr (by ext <;> simp)).of_comp (h.tri A).inv.choose_spec
    (σ.rk_of_above ((t (t k)).shift (θ := π / 2) (-1))).le).mono
  have c (A) : x A ≫ y _ = y A ≫ x _ := by rw [h.right.comm, h.left.map]
  have m : RankLE σ (x J ≫ y _) (r + r) := pair (t (t j)) (by linarith) ((a.comp (y _)).congr (by rw [Category.assoc, c, Category.assoc]))
    ((b.comp (x _)).congr (by rw [c, Category.assoc, Category.assoc, c]))
  exact ((pair j (by linarith) ((pair (t j) (by linarith) a m).pre (𝟙 J)) ((pair (t j) (by linarith) (m.congr (c J)) b).pre (𝟙 J))).mono).rk_le

end FormsAsCovers.Shear
