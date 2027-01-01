import GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Schwarz
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
open FunField
open scoped Pointwise
variable {E L E' : Type} [VField E] [VField L] [VField E'] {n : ℕ} [NeZero n] {F : FunField (lin L) (FarGroup n)} {α : Profile (FarGroup n)}
  {η δ δ' τ κ κ' k k' C f M W : ℝ} {B K : Set (V n)} {A A' : F.K.Sub Unit} {x y : F.VPoint E'} {e : L}

section
omit [NeZero n]

theorem pt_sup (x : F.VPoint E') (o : A ⫫ A') : x.pt (A ⊔ A') = x.pt A ⊔ x.pt A' :=
  x.pt.map_sup_of_rk (by rw [(apart_iff_indep.1 o).rk_sup, (indep_of_apart (by apart)).rk_sup]; simp)

theorem id_apply : ValuedFieldHom.id L e = e := rfl

theorem pt_le (x : F.VPoint E') (l : A ≤ F.emb (ran e)) : x.pt A ≤ ran (x.hom e) := by simpa using x.pt.mono l

theorem pt_sup_compl (x : F.VPoint E') (h : IsProj e) (l : A ≤ F.emb (ran e)) : x.pt (A ⊔ F.emb (ran (1 - e))) = x.pt A ⊔ ran (1 - x.hom e) := by
  have c : x.pt (F.emb (ran (1 - e))) = ran (1 - x.hom e) := by simp
  rw [← c]
  refine x.pt.map_sup_of_rk ((rk_sup_le ..).trans ?_)
  have a := (h.map x.hom).corank (pt_le x l)
  have b := (projAlong_one_sub h.int h.idem).rank
  rw [c]; simp at a b ⊢; linarith

variable (η δ x y A) in
def Agree : Prop := Inside η (δ * (1 - rk A)) (x.pt A) (y.pt A)

variable [Fact (0 < η)]

theorem Agree.sup (h : Agree η δ A x y) (h' : Agree η δ' A' x y) (o : A ⫫ A') : Agree η (δ + δ') (A ⊔ A') x y := by
  have b := Inside.sup_right h' (Z := y.pt A) (by apart) (by apart)
  simp only [sup_comm _ (y.pt A)] at b
  rw [Agree, pt_sup x o, pt_sup y o, (apart_iff_indep.1 o).rk_sup]
  exact ((Inside.sup_right h (by apart) (by apart)).trans b).mono (by simp; linarith)

theorem Agree.abs_le (h : Agree η δ A x y) {Λ : E'} (i : 0 ≤ v Λ) : |length η (x.pt A) Λ - length η (y.pt A) Λ| ≤ δ * (1 - rk A) :=
  abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 ((Inside.symm h (by simp)).le i), sub_le_iff_le_add'.2 (Inside.le h i)⟩

theorem Inside.agree (h : Inside η (δ * (‖e‖ - rk A)) (x.pt A) (y.pt A)) (p : IsProj e) (l : A ≤ F.emb (ran e)) (s : x.hom e = y.hom e) :
    Agree η δ (A ⊔ F.emb (ran (1 - e))) x y := by
  rw [Agree, ← y.pt.rk_eq, pt_sup_compl x p l, pt_sup_compl y p l, (p.map y.hom).corank (pt_le y l), s]
  simpa using h.sup_compl (p.map y.hom) (s ▸ pt_le x l) (pt_le y l)

end

variable [F.Line] (S : Shape α δ C)

variable (η M W B y k A) in
structure Steady : Prop where
  isBundleBase : F.var.Subbundle₃ A
  nonneg : 0 ≤ k
  ht : F.var.ht A ≤ k * W * (1 - rk A)
  slow (a u) : S.φ u ≠ 0 → Agree η (k * (3 * δ)) A (plus y (a + u)) (plus y a)
  few : TranslateVolumeLe B (k * M) {a | ¬Agree η (k * (3 * δ)) A ((plus (F.point 0) a).push y.hom) (plus y a)}

variable [P : Fact (0 < η)] {S}

theorem Steady.sup (h : Steady η k M W B A y S) (h' : Steady η k' M W B A' y S) (o : A ⫫ A') (p : 0 ≤ M) : Steady η (k + k') M W B (A ⊔ A') y S := by
  refine ⟨Class.sup _ h.isBundleBase h'.isBundleBase, add_nonneg h.nonneg h'.nonneg, ?_, fun a u z => ?_, ?_⟩
  · rw [ht_sup_of_indep h.isBundleBase h'.isBundleBase (apart_iff_indep.1 o), (apart_iff_indep.1 o).rk_sup]
    linarith [mul_le_mul_of_nonneg_left h.ht (sub_nonneg.2 (rk_le_one A')), mul_le_mul_of_nonneg_left h'.ht (sub_nonneg.2 (rk_le_one A))]
  · rw [add_mul]; exact (h.slow a u z).sup (h'.slow a u z) o
  rw [add_mul, add_mul]
  exact (h.few.union h'.few (mul_nonneg h.nonneg p) (mul_nonneg h'.nonneg p)).sub fun a z => not_and_or.1 fun c => z (c.1.sup c.2 o)

variable (η M W B y k S) in
def Comes (j : E →ᵥ L) (R : Set Site) (N : (lin E).Sub Unit) (X : V n → (lin E).Sub Unit) (κ : ℝ) : Prop :=
  ∃ A, On R A ∧ Steady η k M W B A y S ∧ 1 - rk A = κ ∧ ∀ a, On R (X a) ∧ ∃ X', On R X' ∧ (plus (F.point 0) a).pt A = linEmb j.toOpHom X' ∧
    ∀ Y Λ, On Rᶜ Y → ran Λ ≤ N → length η (X' ⊔ Y) Λ = length η (X a ⊔ Y) Λ

variable {j : E →ᵥ L} {R R' : Set Site} {N N' : (lin E).Sub Unit} {X X' : V n → (lin E).Sub Unit}

theorem Comes.mul (h : Comes η k M W B y S j R N X κ) (h' : Comes η k' M W B y S j R' N' X' κ') (d : Disjoint R R') (p : 0 ≤ M) :
    Comes η (k + k') M W B y S j (R ∪ R') (N ⊓ N') (X ⊔ X') (κ * κ') := by
  obtain ⟨A, o, s, rfl, h⟩ := h
  obtain ⟨A', o', s', rfl, h'⟩ := h'
  have i := (FunField.on_iff_lies.1 o).apart (FunField.on_iff_lies.1 o') d
  have both {Y Y' : (lin E).Sub Unit} (a : On R Y) (b : On R' Y') : On (R ∪ R') (Y ⊔ Y') := Class.sup _ (on_mono a (by simp)) (on_mono b (by simp))
  refine ⟨A ⊔ A', Class.sup _ (FunField.on_iff_lies.2 ((FunField.on_iff_lies.1 o).mono (by simp))) (FunField.on_iff_lies.2 ((FunField.on_iff_lies.1 o').mono (by simp))),
    s.sup s' i p, by rw [(apart_iff_indep.1 i).rk_sup]; ring, fun a => ?_⟩
  obtain ⟨x, Y, y, e, l⟩ := h a
  obtain ⟨x', Y', y', e', l'⟩ := h' a
  refine ⟨both x x', _, both y y', by simp [pt_sup _ i, e, e'], fun Z Λ z le => ?_⟩
  rw [sup_assoc, l _ _ (Class.sup _ (on_mono y' d.subset_compl_left) (on_mono z (by simp))) (le.trans inf_le_left), sup_left_comm,
    l' _ _ (Class.sup _ (on_mono x d.subset_compl_right) (on_mono z (by simp))) (le.trans inf_le_right), sup_left_comm, ← sup_assoc]; rfl

theorem exists_comes (c : R.Countable) (c' : R'.Countable) (d : Disjoint R R') (oA : On R A) (oN : On R N) (oX : ∀ a, On R (X a)) (b : F.var.Subbundle₃ A)
    (l : A ≤ F.emb (linEmb j.toOpHom N)) (r : rk N - rk A = κ) (value : ∀ a, (plus (F.point 0) a).pt A = linEmb j.toOpHom (X a)) (p : 0 ≤ k) (ht : F.var.ht A ≤ k * W * κ)
    (slow : ∀ a u, S.φ u ≠ 0 → Inside η (k * (3 * δ) * κ) ((plus y (a + u)).pt A) ((plus y a).pt A))
    (few : TranslateVolumeLe B (k * M) {a | ¬Inside η (k * (3 * δ) * κ) (linEmb y.hom.toOpHom ((plus (F.point 0) a).pt A)) ((plus y a).pt A)}) :
    ∃ R, R.Countable ∧ Disjoint R R' ∧ Comes η k M W B y S j R N X κ := by
  obtain ⟨e, he, rfl, o⟩ := exists_proj c' (on_mono oN d.subset_compl_right)
  obtain ⟨T, sub, cT, o⟩ := o.exists_countable
  replace o : Lies (R ∪ T) e := o.mono (by simp)
  replace oX (a) : On (R ∪ T) (X a) := on_mono (oX a) (by simp)
  replace l : A ≤ F.emb (ran (j e)) := by simpa using l
  obtain rfl : ‖j e‖ - rk A = κ := by simpa using r
  have o' : On (R ∪ T) (ran (1 - e)) := on_ran (o.of fun g f => by simp [smul_sub, f])
  have pt (a) : (plus (F.point 0) a).pt (A ⊔ F.emb (ran (1 - j e))) = linEmb j.toOpHom (X a ⊔ ran (1 - e)) := by
    rw [pt_sup_compl _ (he.map j) l, value]; simp [id_apply]
  refine ⟨_, c.union cT, d.union_left (subset_compl_iff_disjoint_right.1 sub), A ⊔ F.emb (ran (1 - j e)),
    Class.sup _ (FunField.on_iff_lies.2 ((FunField.on_iff_lies.1 oA).mono (by simp))) (F.emb.on (by simpa using (linEmb j.toOpHom).on o')), ?_⟩
  have rank : 1 - rk (A ⊔ F.emb (ran (1 - j e))) = ‖j e‖ - rk A := by
    rw [← y.pt.rk_eq, pt_sup_compl y (he.map j) l, ((he.map j).map y.hom).corank (pt_le y l)]; simp
  refine ⟨⟨Class.sup _ b (F.bundle_emb _), p, rank ▸ (Sections.ht_sup_const b (F.const_emb _)).trans ht, fun a u z => (slow a u z).agree (he.map j) l rfl,
    few.sub fun a z i => z (Inside.agree i (he.map j) l rfl)⟩, rank, fun a => ⟨oX a, _, Class.sup _ (oX a) o', pt a, fun Y Λ z k => ?_⟩⟩
  exact he.length_sup ((linEmb j.toOpHom).le_iff.1 (by simpa [value, id_apply] using pt_le (plus (F.point 0) a) l)) ⟨_, on_iff_lies.1 (oX a), on_iff_lies.1 z⟩ ⟨_, o, on_iff_lies.1 z⟩ k

variable (η M W B y S j) in
theorem comes_const (c : R'.Countable) (o : On R'ᶜ N) : ∃ R, R.Countable ∧ Disjoint R R' ∧ Comes η 0 M W B y S j R N ⊥ (rk N) := by
  obtain ⟨R, s, cR, o⟩ := (on_iff_lies.1 o).exists_countable
  have z : Inside η 0 (⊥ : (lin E').Sub Unit) ⊥ := .of_excess_le₂ (by simp)
  exact exists_comes (A := ⊥) cR c (subset_compl_iff_disjoint_right.1 s) (Class.bot _) (on_iff_lies.2 o) (fun _ => Class.bot _) (Class.bot _) bot_le (by simp) (by simp) le_rfl
    (by simpa using (F.ht_emb (ι := Unit) ⊥).le) (by simp [z]) (by simpa [z] using TranslateVolumeLe.empty)

variable [HasPure L] [F.Closed]

end FormsAsCovers.Blur.Curves
