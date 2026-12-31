import ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.FreeResolutions
import ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.SphericalCalculus
import ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.FamilyDefs
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical
namespace ArtinAllFields.SphereSpectrum
open Ch
variable {p : ℕ} [Fact p.Prime] {I J : Type} [SmallCategory I] [SmallCategory J] {T T' X Y : Cx p J} {e e' n : ℤ}

def Cx.Split (T : Cx p J) : Prop := ∃ (R : T.Res) (s : ∀ j, T.M j → R.P.M j), IsMap (𝟭 J) T R.P 0 s ∧ ∀ j x, R.ε j (s j x) = x

theorem Cx.split_of_choice (h : ∀ (X : Cx p J) (S : ∀ j, AddSubgroup (T.M j × X.M j)),
    (∀ i j (φ : i ⟶ j) y x, (y, x) ∈ S i → (T.map φ y, X.map φ x) ∈ S j) → (∀ j y, ∃ x, (y, x) ∈ S j) →
    ∃ H : ∀ j, T.M j →ₗ[ZMod p] X.M j, (∀ i j (φ : i ⟶ j) y, H j (T.map φ y) = X.map φ (H i y)) ∧ ∀ j y, (y, H j y) ∈ S j) : T.Split := by
  obtain ⟨R, hR⟩ := FreeDiagramCells.exists_res T
  let ε j : R.P.M j →ₗ[ZMod p] T.M j := R.isMap.lm j
  have εn i j (φ : i ⟶ j) x : ε j (R.P.map φ x) = T.map φ (ε i x) := R.isMap.nat φ x
  let Ok (n : ℤ) (H : ∀ j, T.M j →ₗ[ZMod p] R.P.M j) := (∀ i j (φ : i ⟶ j) y, H j (T.map φ y) = R.P.map φ (H i y)) ∧
    ∀ j y, H j y ∈ DifferentialGrading.X n ∧ d (H j (d y)) = 0 ∧ ε j (H j y) = (T.isDG j).part n y
  have step n H (ok : Ok (n - 1) H) : ∃ H', Ok n H' ∧ ∀ j y, d (H' j y) = H j (d y) := by
    obtain ⟨H', a, b⟩ := h R.P (fun j => .ofSub {z | z.2 ∈ DifferentialGrading.X n ∧ d z.2 = H j (d z.1) ∧ ε j z.2 = (T.isDG j).part n z.1} ⟨0, by simp⟩
      fun _ a _ b => ⟨add_mem a.1 (neg_mem b.1), by simp [a.2, b.2]⟩)
      (fun i j φ y x (a : x ∈ _ ∧ d x = _ ∧ ε i x = _) => ⟨FreeDiagramCells.map_mem _ φ a.1, by
        simp [Cx.d_map, εn, a.2, ok.1, (T.isHom φ).deg.map_part (T.isDG i) (T.isDG j)]⟩)
      fun j y => hR j n _ ((T.isDG j).part_mem n y) _ (ok.2 j (d y)).1 (ok.2 j y).2.1 (by rw [IsDifferentialGraded.d_part]; exact (ok.2 j _).2.2)
    exact ⟨H', ⟨a, fun j y => ⟨(b j y).1, (b j _).2.1.trans (by simp [(T.isDG j).dd]), (b j y).2.2⟩⟩, fun j y => (b j y).2.1⟩
  choose! nx h₁ h₂ using step
  let H (n : ℕ) : ∀ j, T.M j →ₗ[ZMod p] R.P.M j := n.rec 0 fun n => nx n
  have neg j n (h : n < 0) (y : T.M j) (m : y ∈ DifferentialGrading.X n) : y = 0 := by rwa [(T.isDG j).neg n h] at m
  have ok (n : ℕ) : Ok (n - 1) (H n) := by
    induction n with
    | zero => exact ⟨by simp [H], fun j y => by simp [H, neg j (-1) (by simp) _ ((T.isDG j).part_mem _ y)]⟩
    | succ n ih => rw [Nat.cast_succ, add_sub_cancel_right]; exact h₁ _ _ ih
  choose s hs using fun j => (T.isDG j).exists_glue fun n => H (n + 1).toNat j
  have key j n y (m : y ∈ DifferentialGrading.X n) : s j y ∈ DifferentialGrading.X n ∧ d (s j y) = s j (d y) ∧ ε j (s j y) = y := by
    by_cases hn : n < 0; · simp [neg j n hn y m]
    lift n to ℕ using not_lt.1 hn
    rw [hs j n y m, hs j _ _ ((T.isDG j).d_mem m), sub_add_cancel]
    have := (h₁ _ _ (ok n)).2 j y
    exact ⟨this.1, h₂ _ _ (ok n) j y, this.2.2.trans ((T.isDG j).part_self m)⟩
  have all j : ∀ y, (d (s j y) = s j (d y) ∧ ε j (s j y) = y) ∧ ∀ k (φ : j ⟶ k), s k (T.map φ y) = R.P.map φ (s j y) :=
    (T.isDG j).induct (fun n y m => ⟨(key j n y m).2, fun k φ => by rw [hs j n y m, hs k n _ (FreeDiagramCells.map_mem _ φ m), (ok _).1]⟩)
      (by simp +contextual)
  exact ⟨R, fun j => s j, ⟨⟨fun j => map_add (s j), fun j n y m => FreeDiagramCells.mem_cast (key j n y m).1, fun φ y => (all _ y).2 _ φ⟩,
    fun j y => (all j y).1.1⟩, fun j y => (all j y).1.2⟩

theorem FreeDiagramCells.linear_choice {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module (ZMod p) M] [Module (ZMod p) N]
    (S : AddSubgroup (M × N)) (h : ∀ y, ∃ x, (y, x) ∈ S) : ∃ σ : M →ₗ[ZMod p] N, ∀ y, (y, σ y) ∈ S := by
  obtain ⟨g, hg⟩ := (LinearMap.fst _ M N ∘ₗ (AddSubgroup.toZModSubmodule p S).subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun y => let ⟨x, m⟩ := h y; ⟨⟨_, m⟩, rfl⟩)
  refine ⟨.snd _ M N ∘ₗ Submodule.subtype _ ∘ₗ g, fun y => ?_⟩
  have : ((g y).1.1, (g y).1.2) ∈ S := (g y).2
  rwa [show (g y).1.1 = y from LinearMap.congr_fun hg y] at this

theorem Cx.split_of_subsingleton [Subsingleton J] (h : ∀ (j : J) (φ : j ⟶ j), φ = 𝟙 j) (T : Cx p J) : T.Split :=
  Cx.split_of_choice fun X S _ ex => by
    choose σ hσ using fun j => FreeDiagramCells.linear_choice (p := p) (S j) (ex j)
    refine ⟨σ, fun i j φ y => ?_, hσ⟩
    obtain rfl := Subsingleton.elim i j
    rw [h i φ, T.map_id, X.map_id]

theorem Cx.Split.exists_inv (h : T.Split) (R : T.Res) : ∃ s : ∀ j, T.M j → R.P.M j, IsMap (𝟭 J) T R.P 0 s ∧
    Null (𝟭 J) T T 0 (fun j x => x - R.ε j (s j x)) ∧ Null (𝟭 J) R.P R.P 0 fun j x => x - s j (R.ε j x) := by
  obtain ⟨Q, s, hs, e⟩ := h
  obtain ⟨f, hf, k⟩ := Q.free.exists_lift (u := 𝟭 J) (e := 0) R.isMap R.qis Q.isMap
  have m : IsMap (𝟭 J) T R.P 0 fun j x => f j (s j x) := hs.comp hf
  have a : Null (𝟭 J) T T 0 fun j x => x - R.ε j (f j (s j x)) := (hs.comp_null k).congr fun j x =>
    congrArg (fun y : T.M j => y - R.ε j (f j (s j x))) (e j x)
  exact ⟨_, m, a, R.free.null_of_comp (n := 0) R.isMap R.qis ((IsMap.id _).sub (R.isMap.comp m))
    ((R.isMap.comp_null a).congr fun j x => (R.isMap.map_sub j _ _).symm)⟩

theorem FreeDiagramCells.null_cancel {t : ∀ j, T.M j → T.M j} {f} (h : Null (𝟭 J) T T 0 fun j x => x - t j x) (m : IsMap (𝟭 J) T X e f)
    (k : Null (𝟭 J) T X e fun j x => f j (t j x)) : Null (𝟭 J) T X e f :=
  ((h.comp m (zero_add e)).plus k).congr fun j _ => (m.add j _ _).symm.trans (congrArg (f j) (sub_add_cancel _ _))

def NoMaps (T X : Cx p J) (e : ℤ) : Prop := ∀ (R : T.Res) f, IsMap (𝟭 J) R.P X e f → Null (𝟭 J) R.P X e f

theorem Cx.Split.noMaps_iff (sp : T.Split) : NoMaps T X e ↔ ∀ f, IsMap (𝟭 J) T X e f → Null (𝟭 J) T X e f := by
  refine ⟨fun h f m => ?_, fun h R f m => ?_⟩
  · obtain ⟨s, hs, a, -⟩ := sp.exists_inv T.res
    exact FreeDiagramCells.null_cancel a m (hs.comp_null (h _ _ (T.res.isMap.comp m)))
  · obtain ⟨s, hs, -, a⟩ := sp.exists_inv R
    exact FreeDiagramCells.null_cancel a m (R.isMap.comp_null (h _ (hs.comp m)))

theorem Cx.Split.noMaps_of_bounded (sp : T.Split) (h : ∀ j n (x : T.M j), x ∈ DifferentialGrading.X n → n + e < 0 ∨ x = 0) : NoMaps T X e :=
  sp.noMaps_iff.2 fun f m => Null.zero.congr fun j => (T.isDG j).induct (fun n x hx => by
    obtain h | rfl := h j n x hx
    · exact (AddSubgroup.mem_bot.1 (((X.isDG j).neg _ h).le (m.deg j hx))).symm
    · exact (m.map_zero j).symm) fun x y a b => by rw [m.add, ← a, ← b, add_zero]

variable [StableData p] [Stable p] {t : Lift T} {x : Lift X} {f : ∀ j, T.M j → X.M j}

theorem sph_of_noMaps (h : ∀ n < e, NoMaps T X n) (m : IsMap (𝟭 J) T X e f) : Sph (𝟭 J) t x e f := by
  let u : Discrete Empty ⥤ J := Discrete.functor Empty.elim
  have nu (S U : Cx p (Discrete Empty)) n g : Null (𝟭 _) S U n g := Null.zero.congr fun i => i.as.elim
  refine (t.sph_res T.res).cancel_source T.res.qis m ?_ (zero_add e)
  exact (Stable.kan _ J).rigid T.res.free ⟨Empty, Empty.elim, fun b => b.elim, fun b => b.elim, fun i => i.as.elim⟩
    ((t.res T.res).sph_comap u) (x.sph_comap u) (sph_id _) (fun _ _ _ _ => ⟨_, .zero, nu _ _ _ _⟩) (fun n l g m _ => h n l _ g m)
    (T.res.isMap.comp m) (nu _ _ _ _).sph

end ArtinAllFields.SphereSpectrum
