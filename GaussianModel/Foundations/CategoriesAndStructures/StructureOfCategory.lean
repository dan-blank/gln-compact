import GaussianModel.Foundations.CategoriesAndStructures.InfiniteProduct
import GaussianModel.Foundations.Sites.Supports
import GaussianModel.Foundations.Limit.IncompleteModels

noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits MonoidalCategory Function Lin.Sub Statement
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]
  {P ι κ : Type} [Finite ι] [Finite κ] {W W' : C} {L : Lin} [Ranked L] (τ : Twists C P)

def IsProd (c : Chart L W) (c' : Chart L W') (d : Chart L (W ⊗ W')) : Prop :=
  ∀ {ι κ : Type} [Finite ι] [Finite κ] (X : SumSubobject W ι) (Y : SumSubobject W' κ), (c X).tens (c' Y) = d (X ⊠ Y)

variable {c : Chart L W} {c' : Chart L W'} {d : Chart L (W ⊗ W')}

theorem isProd_of_le (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (X : SumSubobject W ι) (Y : SumSubobject W' κ), d (X ⊠ Y) ≤ (c X).tens (c' Y)) : IsProd c c' d := by
  intro ι κ _ _ X Y
  have b := c.spec.bundle; have b' := c'.spec.bundle
  refine (eq_of_le_of_rk_le (h X Y) ?_).symm
  obtain ⟨Z, l, r, s⟩ := exists_sat (le_top (a := X))
  have e := eq_of_le_of_rk_le (h Z (⊤ : SumSubobject W' κ)) (by simp [subobjectRank_tensor b b', c'.spec.rank, mul_comm])
  have e' := eq_of_le_of_rk_le (h (⊤ : SumSubobject W ι) Y) (by simp [subobjectRank_tensor b b', c.spec.rank])
  simp only [Lax.map_top, tens_top, top_tens] at e e'
  rw [eq_of_le_of_rk_le (c.mono l) (by simp [r]), tens, ← e, ← e', ← d.map_inf, d.rk_eq, d.rk_eq]
  have m := size_modular rank (Z ⊠ ⊤) (⊤ ⊠ Y)
  have t := (size_tensor b b' s (le_top (a := Y))).1
  simp only [subobjectRank_tensor b b', ← r] at m t ⊢; linarith

theorem Cocone.isProd {J : Type} {U : J → C} (K : Cocone U L) {l m s f} [IsIso f] (j : Join U l m s f) (h k n) (u : W ⟶ word U l) (v : W' ⟶ word U m)
    [IsIso u] [IsIso v] : IsProd ((K.φ l h).pull u) ((K.φ m k).pull v) ((K.φ s n).pull ((u ⊗ₘ v) ≫ f)) := by
  obtain ⟨s', f', j', e⟩ := K.join_left l m
  obtain rfl := j.eq.trans j'.eq.symm
  obtain rfl := j.unique j'
  refine isProd_of_le fun X Y => ?_
  obtain ⟨⟨A, x, -, rfl⟩, B, y, -, rfl⟩ := And.intro (exists_im X) (exists_im Y)
  simp only [Chart.pull_apply, im_tensor, push_im]
  refine le_inf (le_inter_iff.2 fun i => ?_) (le_inter_iff.2 fun i => ?_)
  · rw [← e n h]; refine Lax.le_comap _ (map_le_iff.1 ?_)
    rw [map_im]; exact im_le_im (A ◁ (y i ≫ v)) fun _ => by
      simp only [Mat.pull_app]; rw [tensorHom_comp_tensorHom_assoc, tensorHom_def'_assoc]
  · rw [← K.join_right j n k]; refine Lax.le_comap _ (map_le_iff.1 ?_)
    rw [map_im, up_im, push_im]; exact im_le_im ((x i ≫ u) ▷ B) fun _ => by
      simp only [Mat.pull_app]; rw [tensorHom_comp_tensorHom_assoc, MonoidalCategory.tensorHom_def_assoc]

namespace Atlas
variable (𝒜 : Atlas C L)

def Near (D : ι → DivisorGroup P) (Y' Y : L.Sub ι) (a m : ℝ) : Prop :=
  ∀ X, Y' ≤ X → X ≤ Y → 𝒜.chartDegree τ D X - 𝒜.chartDegree τ D Y' ≤ a * (rk X - rk Y') + m

end Atlas

variable (C) in
abbrev factor (a : Site × {W : C // Spectator W}) : C := a.2

namespace Colimit
variable (K : Colimit (factor C) L)

def move (g : Equiv.Perm Site) : Emb L L := (K.exists_rename (g.injective.prodMap injective_id) fun _ => rfl).choose

theorem move_apply (g : Equiv.Perm Site) (l h) (X : SumSubobject _ ι) : K.move g (K.φ l h X) = K.φ (l.map (Prod.map g id))
    (h.map (g.injective.prodMap injective_id)) (push (eqToHom (word_map (U := factor C) (g := Prod.map g id) (fun _ => rfl) l)) X) :=
  (K.exists_rename (g.injective.prodMap injective_id) fun _ => rfl).choose_spec ..

def sites {α : Type} (l : List (Site × α)) : Set Site := Prod.fst '' {a | a ∈ l}

theorem countable_sites {α : Type} (l : List (Site × α)) : (sites l).Countable := (l.finite_toSet.image _).countable

theorem move_fixed {l} {Y : L.Sub ι} (h : K.Has l Y) (g : Equiv.Perm Site) (e : ∀ s ∈ sites l, g s = s) : K.move g Y = Y := by
  obtain ⟨h, X, rfl⟩ := h
  have : l.map (Prod.map g id) = l.map id := List.map_congr_left fun a m => Prod.ext (e _ ⟨a, m, rfl⟩) rfl
  rw [move_apply, K.cast_eq (k := h) (this.trans l.map_id) _ rfl]; simp

@[reducible] def sited : Sited L where
  perm := K.move
  perm_one Y := (K.onto Y).elim fun _ h => K.move_fixed h 1 fun _ _ => rfl
  perm_mul g g' Y := by
    obtain ⟨l, h, X, rfl⟩ := K.onto Y
    simp only [move_apply, push_push, eqToHom_trans]; exact K.cast_eq (by rw [List.map_map]; rfl) ..
  exists_fixed Y := (K.onto Y).elim fun l h => ⟨_, countable_sites l, K.move_fixed h⟩

theorem exists_away {S A : Set Site} {Y : L.Sub ι} (h : letI := K.sited; On S Y) (a : A.Countable) (d : Disjoint A S) :
    ∃ l, K.Has l Y ∧ Disjoint A (sites l) := by
  obtain ⟨T, sub, t, e⟩ := h
  obtain ⟨l, h, X, rfl⟩ := K.onto Y
  obtain ⟨g, fix, k⟩ := exists_copy t ((countable_sites l).mono Set.sdiff_subset) a Set.disjoint_sdiff_right
  refine ⟨_, ⟨_, _, (K.move_apply g l h X).symm.trans (e g fix)⟩, Set.disjoint_right.2 ?_⟩
  rintro _ ⟨_, n, rfl⟩
  obtain ⟨a, m, rfl⟩ := List.mem_map.1 n
  by_cases p : a.1 ∈ T
  · simpa [fix _ p] using Set.disjoint_right.1 d (sub p)
  · exact Set.disjoint_right.1 k ⟨_, ⟨⟨a, m, rfl⟩, p⟩, rfl⟩

theorem mem_atlas (l h) : K.atlas.Mem ((K.φ l h).pull (𝟙 _)) := ⟨l, h, _, _, rfl⟩

theorem exists_prod {l m} (h k) (n : (l ++ m).Nodup) (u : W ⟶ word (factor C) l) (v : W' ⟶ word (factor C) m) [IsIso u] [IsIso v] :
    ∃ d, K.atlas.Mem d ∧ IsProd ((K.φ l h).pull u) ((K.φ m k).pull v) d := by
  obtain ⟨f, j⟩ := exists_join (factor C) l m
  have := j.isIso
  exact ⟨_, ⟨_, n, (u ⊗ₘ v) ≫ f, inferInstance, rfl⟩, K.isProd j h k n u v⟩

theorem split {S : Set Site} {X : L.Sub ι} {Y : L.Sub κ} (hX : letI := K.sited; On S X) (hY : letI := K.sited; On Sᶜ Y) :
    ∃ (W W' : C) (c : Chart L W) (c' : Chart L W') (d : _), K.atlas.Mem c ∧ K.atlas.Mem c' ∧ K.atlas.Mem d ∧ IsProd c c' d ∧
      (∃ Z, c Z = X) ∧ ∃ Z, c' Z = Y := by
  let _ := K.sited
  obtain ⟨T, sub, t, hY⟩ := On.exists_countable hY
  obtain ⟨l, ⟨h, X, rfl⟩, a⟩ := K.exists_away hX t (Set.subset_compl_iff_disjoint_right.1 sub)
  obtain ⟨m, ⟨k, Y, rfl⟩, b⟩ := K.exists_away hY (countable_sites l) a.symm
  obtain ⟨d, md, p⟩ := K.exists_prod h k (h.append k fun a p q => Set.disjoint_left.1 b ⟨a, p, rfl⟩ ⟨a, q, rfl⟩) (𝟙 _) (𝟙 _)
  exact ⟨_, _, _, _, d, K.mem_atlas l h, K.mem_atlas m k, md, p, ⟨X, by simp⟩, Y, by simp⟩

@[reducible] def tensor : Tensor L where
  toSited := K.sited
  rk_tens h k := by
    obtain ⟨W, W', c, c', d, -, -, -, p, ⟨X, rfl⟩, Y, rfl⟩ := K.split h k
    rw [p]; simp [subobjectRank_tensor c.spec.bundle c'.spec.bundle]

theorem atlasDegree_move (g) (D : ι → DivisorGroup P) (Y) : K.atlas.chartDegree τ D (K.move g Y) = K.atlas.chartDegree τ D Y := by
  obtain ⟨N, h⟩ := exists_bound D
  obtain ⟨W, c, m, X, s, rfl⟩ := K.atlas.cover_sat τ Y h
  rw [K.atlas.atlasDegree_chart_of_sat τ m h s]
  obtain ⟨l, d, f, _, rfl⟩ := m
  rw [Chart.pull_apply, move_apply, push_push, ← Chart.pull_apply]
  exact K.atlas.atlasDegree_chart_of_sat τ ⟨_, _, _, _, rfl⟩ h s

def chart (s : Site) (h : Spectator W) : Chart L W := (K.φ [(s, ⟨W, h⟩)] (by simp)).pull (ρ_ W).inv

theorem invariant : @Invariant L K.sited (K.atlas.degrees τ) :=
  letI := K.sited; letI := K.atlas.degrees τ
  ⟨fun _ _ h => h, fun g _ _ => congrArg (-·) (K.atlasDegree_move τ g _ _), fun g D _ => congrArg₂ (· - ·) (K.atlasDegree_move τ g D _) (K.atlasDegree_move τ g _ _)⟩

end Colimit
end GaussianFoundations.Bridge
