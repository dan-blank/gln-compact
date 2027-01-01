import GaussianModel.FormsAsCovers.Sheaf.Fibre.FrameLimits

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Bands
open CategoryTheory Limits Filter Topology RamanujanBound FormsAsCovers.Sheaf FormsAsCovers.Sheaf.Fibre
open NullSerreQuotient (Q)

variable {C K : Type*} [Category C] [Abelian C] [Category K] [Abelian K] [SemiLength K] {ε : ℝ}

section
variable [SemiLength C] {S : Type*} {E : K ⥤ C} (act : S → (E ⟶ E))

def Generic : Prop := ∀ {ι : Type} [Countable ι] {A : ι → K} {X Y : ι → C} (u : ∀ k, X k ⟶ E.obj (A k)) (v : ∀ k, E.obj (A k) ⟶ Y k) (f : ι → S),
  ∃ g, ∀ k, rank (u k ≫ (act (f k)).app _ ≫ v k) ≤ 2 * rank (u k ≫ (act g).app _ ≫ v k)

def Closed : Prop := ∀ {A : K} {Y : C} (j : Y ⟶ E.obj A) {θ : ℝ}, (∀ f, exc j (j ≫ (act f).app A) ≤ θ) →
  ∃ (A' : K) (a : A ⟶ A'), rank (j ≫ E.map a) ≤ θ ∧ len (E.obj A) ≤ rank (E.map a) + rank j + θ

theorem exists_ends {A : C} {X Y : NullSerreQuotient C} (u : X ⟶ (Q C).obj A) (v : (Q C).obj A ⟶ Y) :
    ∃ (X' Y' : C) (u' : X' ⟶ A) (v' : A ⟶ Y'), ∀ f : A ⟶ A, rank (u ≫ (Q C).map f ≫ v) = rank (u' ≫ f ≫ v') := by
  obtain ⟨X, rfl⟩ := NullSerreQuotient.obj_surjective X
  obtain ⟨Y, rfl⟩ := NullSerreQuotient.obj_surjective Y
  obtain ⟨X', u', s, _, a⟩ := NullSerreQuotient.exists_rightFraction u
  obtain ⟨Y', v', t, _, b⟩ := NullSerreQuotient.exists_leftFraction v
  refine ⟨X', Y', u', v', fun f => ?_⟩
  rw [← NullSerreQuotient.rank_map (u' ≫ _), Functor.map_comp, Functor.map_comp, ← a, ← b, ← rank_comp_mono _ ((Q C).map t), ← rank_epi_comp ((Q C).map s)]
  simp only [Category.assoc]

theorem exists_mono {A : C} {Y : NullSerreQuotient C} (j : Y ⟶ (Q C).obj A) : ∃ (Z : C) (i : Z ⟶ A), Mono i ∧
    (∀ {A' θ} (a : A ⟶ A'), rank (i ≫ a) ≤ θ → len A ≤ rank a + rank i + θ →
      rank (j ≫ (Q C).map a) ≤ θ ∧ len ((Q C).obj A) ≤ rank ((Q C).map a) + rank j + θ) ∧
    ∀ f, exc ((Q C).map i) ((Q C).map i ≫ f) ≤ exc j (j ≫ f) := by
  obtain ⟨Z, i, m, e, w⟩ := NullSerreQuotient.exists_subobject (image.ι j)
  obtain ⟨p, _, rfl⟩ : ∃ p : Y ⟶ _, Epi p ∧ p ≫ (Q C).map i = j := ⟨factorThruImage j ≫ e.hom, inferInstance, by rw [Category.assoc, w, image.fac]⟩
  refine ⟨Z, i, m, fun a x y => ?_, fun f => ?_⟩
  · rw [Category.assoc, rank_epi_comp, rank_epi_comp p, ← Functor.map_comp, NullSerreQuotient.rank_map, NullSerreQuotient.rank_map, NullSerreQuotient.rank_map]; exact ⟨x, y⟩
  have a := rank_comp_le_exc_add_rank_comp (p ≫ (Q C).map i) ((p ≫ (Q C).map i) ≫ f) (cokernel.π ((Q C).map i))
  rw [Category.assoc p _ (cokernel.π _), cokernel.condition, comp_zero, RamanujanBound.rank_zero, add_zero] at a
  exact .trans (by simp only [exc, Category.assoc, rank_epi_comp p, le_refl]) a

end

variable {P : Type*} [Category P] [Preadditive P] [HasFiniteBiproducts P] [Length C] {L : Line P} {W : P ⥤ C} [W.Additive] (B : Band L W) (thick : L.Thick W)

include thick

theorem closed_family (wide : ∀ V, Epi (B.π.app (L.τ.obj V))) {X} {Z : BddFamily (hyperfilter ℕ) fun _ => C} (i : Z ⟶ B.terms X) [Mono i] {θ : ℝ} {t : ℕ → ℝ}
    (lim : Tendsto t (hyperfilter ℕ) (𝓝 θ)) (le : ∀ n f, exc (i.hom n) (i.hom n ≫ B.times f (X.obj n)) ≤ t n) : ∃ (X' : _) (a : X ⟶ X'),
      rank (i ≫ Atlas.termsHom a) ≤ θ ∧ len (B.terms X) ≤ rank (Atlas.termsHom a) + rank i + θ := by
  have : ∀ n, Mono (i.hom n) := fun n => (BddFamily.eval (hyperfilter ℕ) (fun _ => C) n).map_mono i
  choose A' a epi x y using fun n : ℕ => B.exists_near_kernel thick (A := X.obj n) (i.hom n) wide (le n) (Nat.one_div_pos_of_nat (n := n))
  let X' : BddFamily (hyperfilter ℕ) fun _ => Formulas B.T :=
    ⟨A', X.2.imp fun _ h => h.mono fun n => (len_le_of_epi ((Formula.lift B.T).map (a n))).trans⟩
  let b : X ⟶ X' := BddFamily.homMk a
  have zero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  rw [rank_of_mono i]
  exact ⟨X', b, (le_of_tendsto_of_tendsto' (BddFamily.tendsto_rank (i ≫ Atlas.termsHom b)) (lim.add (zero.const_mul 2)) x).trans (by simp),
    (le_of_tendsto_of_tendsto' (B.terms X).tendsto_len (((BddFamily.tendsto_rank (Atlas.termsHom b)).add Z.tendsto_len).add (lim.add zero)) y).trans (by simp)⟩

theorem closed (wide : ∀ V, Epi (B.π.app (L.τ.obj V))) : Closed (B.act (hyperfilter ℕ)) := fun {A Y} j θ h => by
  obtain ⟨X, rfl⟩ := NullSerreQuotient.obj_surjective A
  obtain ⟨Z, i, _, same, keeps⟩ := exists_mono (A := B.terms X) j
  obtain ⟨t, lim, le⟩ := B.exists_uniform (θ := θ) i i fun f => (keeps _).trans (h f)
  obtain ⟨X', a, x, y⟩ := closed_family B thick wide i lim le
  refine ⟨(Q _).obj X', (Q _).map a, ?_⟩
  rw [← Atlas.eval_map a]
  exact same (Atlas.termsHom a) x y

end FormsAsCovers.GenericFibreTheory.Bands
