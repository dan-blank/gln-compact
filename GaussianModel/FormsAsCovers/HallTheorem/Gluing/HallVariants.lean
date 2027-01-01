import GaussianModel.FormsAsCovers.HallTheorem.Gluing.SelfGluing
import GaussianModel.FormsAsCovers.HallTheorem.Main
import GaussianModel.Ramanujan.LengthCategory.Ultraproduct

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall

open CategoryTheory Limits GaussianFoundations GaussianFoundations.Laurent RamanujanBound Filter Topology

universe u v

variable {R : Type} [OpField R] {C : Type u} [Category.{v} C] [Abelian C] [SemiLength C] {X Y : C} {S : Set Site} {ι J K : Type} [Finite ι] [Finite J]
  [Finite K] {ε : ℝ}

theorem Glue.exists_fresh_units (c : S.Countable) (μ : Type) [Fintype μ] [DecidableEq μ] [Nonempty μ] (b : ι → R) : ∃ e : μ → μ → R,
    (∀ i j, Lies Sᶜ (e i j)) ∧ (∀ i j k l, e i j * e k l = if j = k then e i l else 0) ∧ ∑ i, e i i = 1 ∧ ∀ k l i, b i * e k l = e k l * b i := by
  obtain ⟨e, mul, sum, -⟩ := Laurent.exists_matrix_units (R := R) μ
  obtain ⟨T, t, l⟩ := exists_lies b
  obtain ⟨g, -, k⟩ := (Lies.of_fixed (x := (1 : R)) smul_one).exists_copy (c.union t) (Nominal.lies e)
  refine ⟨g • e, fun i j => ((k.apply i).apply j).mono (by simp), fun i j k l => ?_, by simp [← Finset.smul_sum, sum], fun i j n =>
    ((l.apply n).apart ((k.apply i).apply j) (Set.disjoint_compl_right_iff_subset.2 Set.subset_union_right)).commute⟩
  simp only [Pi.smul_apply, ← smul_mul', mul, smul_ite, smul_zero]

theorem hasSpectators_field : HasSpectators R := fun μ _ _ _ _ _ b => (Glue.exists_fresh_units Set.countable_empty μ b).imp fun _ => And.right

theorem exists_iso_of_len (ρ : R →+* End X) (ρ' : R →+* End Y) (e : len X = len Y) :
    ∃ (E : Hall.Extension.{max 1 u v} ℤ C) (τ : E.J.obj X ⟶ E.J.obj Y), IsIso τ ∧ ∀ x, E.J.map (act ρ x) ≫ τ = τ ≫ E.J.map (act ρ' x) := by
  obtain ⟨_, _, h⟩ := exists_genericMap_int ρ ρ'
  obtain ⟨E, τ, h⟩ := h.exists_self
  exact ⟨E, τ, h.isIso_of_spectators hasSpectators_field fun x => (rank_action ρ x).trans (e ▸ rank_action ρ' x).symm, h.comm⟩

def linearAt (ρ : R →+* End X) (ρ' : R →+* End Y) (φ : ι → (X ⟶ Y)) (L : List (R × ι × R)) : X ⟶ Y :=
  (L.map fun t => act ρ t.2.2 ≫ φ t.2.1 ≫ act ρ' t.1).sum

omit [SemiLength C] [Finite ι] in
theorem Affine.asHom_eval (E : Affine R ι) (ρ : R →+* End X) (φ : ι → (X ⟶ X)) : (E.eval ρ φ).asHom = act ρ E.const + linearAt ρ ρ φ E.terms := rfl

variable [IsHard (lin R)]

theorem hall_two (ρ : R →+* End X) (ρ' : R →+* End Y) (e : len X = len Y) (c : S.Countable) {φ : ι → (X ⟶ Y)} (wild : ∀ i, ActsOn ρ ρ' S (φ i))
    (E : J → List (R × ι × R)) (solves : ∀ j, linearAt ρ ρ' φ (E j) = 0) (P : K → List (R × ι × R)) (pos : 0 < ε) :
    ∃ ψ : ι → R, (∀ j, ‖Affine.eval ⟨0, E j⟩ (.id R) ψ‖ ≤ ε) ∧ ∀ k, RamanujanBound.rank (linearAt ρ ρ' φ (P k)) ≤ len X * (‖Affine.eval ⟨0, P k⟩ (.id R) ψ‖ + ε) := by
  obtain z | large := (len_nonneg X).eq_or_lt
  · exact ⟨0, by simp [Affine.eval, pos.le], fun k => (rank_le_src _).trans (by simp [← z])⟩
  obtain ⟨G, τ, _, n⟩ := exists_iso_of_len ρ' ρ e.symm
  replace large : 0 < len (G.J.obj X) := by rwa [len_obj G.J.toFunctor, one_mul]
  have k (L) : (Affine.eval ⟨0, L⟩ (mapAction ρ G.J.toFunctor) fun i => G.J.map (φ i) ≫ τ).asHom = G.J.map (linearAt ρ ρ' φ L) ≫ τ := by
    rw [Affine.asHom_eval, map_zero, zero_add]
    induction L with
    | nil => simp [linearAt]
    | cons t L h => simpa [linearAt, n] using h
  refine (hall (mapAction ρ G.J.toFunctor) c (φ := fun i => G.J.map (φ i) ≫ τ) (fun i x l => ?_) (⟨0, E ·⟩) (fun j => (k _).trans (by simp [solves]))
    (⟨0, P ·⟩) pos).imp fun ψ => .imp_right fun h j => ?_
  · have : act ρ x ≫ φ i = φ i ≫ act ρ' x := wild i x l
    change G.J.map (act ρ x) ≫ _ = _ ≫ G.J.map (act ρ x)
    rw [← Functor.map_comp_assoc, this]; simp [n]
  · simpa only [k, rank_comp_mono, RamanujanBound.rank_map G.J.toFunctor, len_obj G.J.toFunctor, one_mul] using h j

theorem hall_two_hom (ρ : R →+* End X) (ρ' : R →+* End Y) (e : len X = len Y) (c : S.Countable) {φ : X ⟶ Y} (wild : ActsOn ρ ρ' S φ) (y x : J → R)
    (comm : ∀ j, act ρ (y j) ≫ φ = φ ≫ act ρ' (x j)) (p q : K → R) (pos : 0 < ε) :
    ∃ ψ : R, (∀ j, ‖ψ * y j - x j * ψ‖ ≤ ε) ∧ ∀ k, RamanujanBound.rank (act ρ (p k) ≫ φ ≫ act ρ' (q k)) ≤ len X * (‖q k * ψ * p k‖ + ε) := by
  obtain ⟨ψ, h⟩ := hall_two ρ ρ' e c (φ := fun _ : Unit => φ) (fun _ => wild) (fun j => [(1, (), y j), (-x j, (), 1)]) (by simp [linearAt, comm])
    (fun k => [(q k, (), p k)]) pos
  exact ⟨ψ (), by simpa [Affine.eval, linearAt, sub_eq_add_neg] using h⟩

end FormsAsCovers.Hall
