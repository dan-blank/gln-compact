import GaussianModel.FormsAsCovers.HallTheorem.Angles.ProductOfLines.AddingLine
import GaussianModel.FormsAsCovers.HallTheorem.Angles.ProductOfLines.PairRank
import GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.Main
import GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.ConeSectionsCorank
import GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.ProjectiveSpaceAndLines
import GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.Twist
import GaussianModel.FormsAsCovers.HallTheorem.Angles.HallPencils.Main

noncomputable section

namespace FormsAsCovers.Hall.Angles.OnLines

open CategoryTheory Limits RamanujanBound RamanujanBound.Lines RamanujanBound.Axes RamanujanBound.Axes.Large Real Finset FormsAsCovers.Hall.Angles.Free
open scoped UpperHalfPlane

variable {r : ℕ} {I : Finset (Fin r)} {t d : Fin r → ℤ} {θ : ℝ}

section

variable {R : Type} [Ring R] [BigLength R]

theorem vanishes_O (a : Fin r → ℤ) (W : Val R) (i) : Vanishes i (a i - 1) ((O (lines r) R a).obj W).obj := fun b e n => by
  rw [← sub_add_cancel b a, ← cohomologyLength_twist₂]
  refine Box.vanishes (c := -1) (i := i) (.inl rfl) (fun b m e n => ?_) _ (by simp [e]) n
  have : IsEmpty (Mon (fun s : Fin r × Fin 2 => (Pi.single s.1 1 : Fin r → ℤ)) a (b + a)) := ⟨fun ⟨d, h⟩ => by
    have := h.nonneg (i, 0); have := h.nonneg (i, 1); have := congr_fun h.2 i
    simp [wt, Fintype.sum_prod_type_right, Pi.single_apply] at this; omega⟩
  rw [cohomologyLength_twist₂, cohomologyLength_O_eq_ite W fun i => by have := Lines.mem_box.1 m i; simp; omega, Fintype.card_eq_zero]
  simp

theorem Component.fits (c : Component R I t) {σ z} (h : IsFamily I (fun E : Lines.Part R I => E.obj) σ) (p : Positive σ)
    (m : ∀ i, (if i ∈ I then 0 else -1) ≤ t i ∧ t i ≤ 0) (l : ∑ i ∈ I, (low (z i) + π) < θ + π / 2) (u : θ < π / 2) :
    Fits (((σ z).rankFn θ).comap c.C) := by
  have := sum_le_sum (s := I) fun i _ => (top_lt (z i)).le
  refine ⟨fun Y v => ?_, fun a W n j k => ?_⟩ <;> rw [RankFn.comap_dim, dim_rankFn]
  · exact (σ z).rk_of_below (c.isBelow h (m · |>.1) z (k := -1) fun b l n _ => v b l n (by omega))
  have := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ -1 from mod_cast Int.le_sub_one_of_lt k) pi_pos.le
  refine (σ z).rk_of_above (a := θ + π / 2) (.of_iso ((p (fun i => (1 - a i).toNat) z (c.C.obj _) (fun b o q w => ?_) (θ - π / 2) (by linarith)).shift j)
    ((c.C.commShiftIso j).app _).symm)
  rw [c.cohomologyLength_forward _ b o]
  obtain w | ⟨i, e, w⟩ := w
  · exact cohomologyLength_of_obj_eq_zero _ _ (.inl w)
  · exact vanishes_O a W i _ (by have u := m i; have v := n i; simp [e] at u v ⊢; omega) _

theorem rk_base {E} (b : (base r R).below 0 E) (l : 0 < θ + π / 2) (u : θ < π / 2) : (base r R).rk θ E = cos θ * (E.obj.obj.hl 1 0).toReal := by
  have t := (base r R).cuts (-π) E
  have one : 1 ∈ box r 0 := Lines.mem_box.2 (by simp)
  have neg {a} (m) {n} (l : n < 0) := standard_above.1 t.3 a m n (by nlinarith [pi_pos, show (n : ℝ) ≤ -1 from mod_cast Int.le_sub_one_of_lt l])
  rw [← (base r R).rk_hi (a := -π) E, (base r R).rk_eq_proj ⟨standard_above.2 fun a m n k => neg m (Int.cast_lt_zero.1
    (neg_of_mul_neg_left (k.trans_lt (by linarith)) pi_pos.le)), (b.hi _).mono⟩,
    cohomologyLength_eq_add_of_cuts (E := E.obj) ⟨t.1.map (along R ∅).ι, t.2, t.3⟩ one 0, ObjectProperty.ι_obj, standard_below.1 t.2 1 one 0 (by simpa using pi_pos), zero_add]
  suffices (base r R).Z ((base r R).hi (-π) E) = (((base r R).hi (-π) E).obj.obj.hl 1 0).toReal by simp [Stability.proj, this]
  refine (sum_eq_single_of_mem 1 one fun a m n => ?_).trans ?_
  · simp [chi, fun j => cohomologyLength_eq_zero_of_eq_one_off (E := (base r R).hi (-π) E) (n := j) m fun e => (n (funext fun i => e i (by simp))).elim]
  rw [chi, finsum_eq_single _ 0 fun j n => ?_]
  · simp
  · obtain n | n := n.lt_or_gt
    · simp [neg one n]
    · simp [standard_below.1 (b.hi (-π)) 1 one j (by positivity)]

theorem rk_comap (σ : Stability (Lines.Part R (univ : Finset (Fin r)))) (E) : (σ.comap (toPart r R)).rk θ E = σ.rk θ ((toPart r R).obj E) := by
  have k (a) : (σ.comap (toPart r R)).proj θ ((σ.comap (toPart r R)).lo a E) = σ.proj θ (σ.lo a ((toPart r R).obj E)) :=
    have t := (σ.comap (toPart r R)).cuts a E
    have s : σ.Cuts a _ _ _ := ⟨t.1.map (toPart r R), t.2, t.3⟩
    ((σ.proj_additive θ).iso s.loIso).symm
  rw [Stability.rk_eq_sub, Stability.rk_eq_sub, k, k]

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {T : Type*} [Category T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [IsTriangulated T]
  {σ : Stability D} {τ : Stability T} {i : T ⥤ D} {U : D ⥤ T} {s : D ⥤ D} [i.Full] [i.Faithful] [U.CommShift ℤ] [U.IsTriangulated] [s.CommShift ℤ]
  [s.IsTriangulated] [s.IsEquivalence] {z : ℍ}

end

open scoped ModuleCat.Algebra

variable (F : Type) [GaussianFoundations.Laurent.OpField F] [Algebra ℚ F] [IsHard (GaussianFoundations.Laurent.lin F)] {J : Type 1} (R : J → Type) [∀ j, Ring (R j)] [∀ j, Algebra ℚ (R j)]
  [∀ j, BigLength (R j)] [∀ j, Split (R j)] [∀ j, Acts F (Val (R j))]

end FormsAsCovers.Hall.Angles.OnLines
