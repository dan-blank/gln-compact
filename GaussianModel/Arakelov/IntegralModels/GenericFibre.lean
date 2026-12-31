import GaussianModel.Arakelov.IntegralModels.Defs
import GaussianModel.Arakelov.IntegralModels.ConjugatePoints
import GaussianModel.Varieties.WeilCohomology.MapsDefinedByForms

noncomputable section
namespace Arakelov.Statement.Model
open MvPolynomial GaussianVarieties GaussianVarieties.Weil RamanujanBound RamanujanBound.Variety Filter
variable {X : Factor} (𝒳 : Model X) (K : Type) [Field K] [CharZero K]

theorem idealOver_int : 𝒳.idealOver ℤ = 𝒳.ideal := by
  rw [idealOver, show MvPolynomial.map (Int.castRingHom ℤ) = RingHom.id (𝒳.Poly ℤ) from RingHom.ext map_id, Ideal.map_id]

instance : IsAddTorsionFree (𝒳.var ℤ).A := ⟨fun n z => (𝒳.reduce_surjective ℤ).forall₂.2 fun f g e => by
  dsimp only at e
  rw [← map_nsmul, ← map_nsmul] at e
  rw [← sub_eq_zero, ← map_sub, reduce_eq_zero, idealOver_int, mem_ideal] at e ⊢
  simpa [sub_eq_zero, z] using e⟩

abbrev coords (x : X.points Qbar) (s : 𝒳.Var) := (𝒳.map s.1 x).1.rep s.2

theorem coords_mem (x) : 𝒳.coords x ∈ 𝒳.points Qbar :=
  ⟨fun i => have ⟨j, n⟩ := exists_rep (𝒳.map i x); ⟨⟨i, j⟩, rfl, n⟩, fun _ m => by simpa using! mem_ideal.1 m x 1⟩

variable {𝒳} in
theorem mem_ideal_on {f} : f ∈ 𝒳.ideal ↔ ∀ x (v : 𝒳.Var → Qbar), (∀ i, LiesOnLine₂ (v ⟨i, ·⟩) (𝒳.map i x)) → aeval v f = 0 :=
  mem_ideal.trans <| forall_congr' fun x => ⟨fun h v o => by choose t e using o; convert h t; apply e, fun h t => h _ fun i => ⟨t i, fun _ => rfl⟩⟩

theorem _root_.Arakelov.exists_ratio {J K : Type} [Field K] {u v : J → K} (h : ∀ j l, u j * v l = u l * v j) : (∃ j, v j ≠ 0) → ∃ c, ∀ j, u j = c * v j :=
  fun ⟨l, n⟩ => ⟨u l / v l, fun j => by rw [div_mul_eq_mul_div, ← h, mul_div_cancel_right₀ _ n]⟩

theorem _root_.Arakelov.IsFormula.on {X Y : Factor} {f : X.points Qbar → Y.points Qbar} {n F v x} (h : IsFormula f n F) (o : LiesOnLine₂ v x) :
    LiesOnLine₂ (fun j => aeval v (F j)) (f x) ∧ ((∃ j, v j ≠ 0) → (∃ j, aeval x.1.rep (F j) ≠ 0) → ∃ j, aeval v (F j) ≠ 0) := by
  obtain ⟨c, e⟩ := o
  simp only [funext e, aeval_smul (h.1 _)]
  exact ⟨(h.2 x).mul _ fun _ => rfl, by simp +contextual⟩

variable {𝒳 K} in
theorem exists_ne {v} (h : v ∈ 𝒳.points K) (i) : ∃ j, v ⟨i, j⟩ ≠ 0 := by obtain ⟨⟨_, j⟩, rfl, n⟩ := h.1 i; exact ⟨j, n⟩

structure Chart where
  n : 𝒳.ι → ℕ
  a : 𝒳.ι → ℤ
  f : 𝒳.Var → MvPolynomial X.Var ℤ
  g : X.Var → 𝒳.Poly ℤ
  formula (i) : IsFormula (𝒳.map i) (n i) (f ⟨i, ·⟩)
  mem (j) : g j ∈ 𝒳.forms ℤ a
  on {x} {v : 𝒳.Var → Qbar} : (∀ i, LiesOnLine₂ (v ⟨i, ·⟩) (𝒳.map i x)) → LiesOnLine₂ (fun j => aeval v (g j)) x

namespace Chart
variable {𝒳 K} (c : 𝒳.Chart) {v : 𝒳.Var → K}

def Covers (v : 𝒳.Var → K) : Prop := (∀ i, ∃ j, aeval v (aeval c.g (c.f ⟨i, j⟩)) ≠ 0) ∧ ∃ j, aeval v (c.g j) ≠ 0

theorem inverse (h : v ∈ 𝒳.points K) : (∀ p ∈ X.eqs, aeval v (aeval c.g p) = 0) ∧ ∀ i, ∃ t, ∀ j, aeval v (aeval c.g (c.f ⟨i, j⟩)) = t * v ⟨i, j⟩ := by
  refine ⟨fun p m => h.2 _ (mem_ideal_on.2 fun x w o => (comp_aeval_apply ..).trans ((c.on o).eqs m)), fun i => exists_ratio (fun j l => ?_) (exists_ne h i)⟩
  simpa only [map_sub, map_mul, aeval_X, sub_eq_zero] using h.2 (aeval c.g (c.f ⟨i, j⟩) * .X ⟨i, l⟩ - aeval c.g (c.f ⟨i, l⟩) * .X ⟨i, j⟩) <| mem_ideal_on.2 fun x w o => by
    simpa only [map_sub, map_mul, aeval_X, sub_eq_zero, comp_aeval_apply] using ((c.formula i).on (c.on o)).1.minor (o i) j l

end Chart

theorem exists_covers_rat {v} (h : v ∈ 𝒳.points Qbar) : ∃ (x : _) (c : 𝒳.Chart), c.Covers v ∧ ∀ i, LiesOnLine₂ (v ⟨i, ·⟩) (𝒳.map i x) := by
  obtain ⟨i, g, e⟩ := 𝒳.embeds
  obtain ⟨y, o⟩ := exists_on (P := 𝒳.target i) (v := (v ⟨i, ·⟩)) (exists_ne h i) fun f m => by
    simpa only [aeval_rename, Function.comp_def] using! h.2 (rename (Sigma.mk i) f) (mem_ideal_on.2 fun x w o => by rw [aeval_rename]; exact (o i).eqs m)
  obtain ⟨m, G, p, q⟩ := (eventually_formula g y).exists
  choose n F r s using fun i => (eventually_formula (𝒳.map i) (g y)).exists
  have val (v : 𝒳.Var → Qbar) (j) : aeval v (aeval (fun j => (.X ⟨i, j⟩ : 𝒳.Poly ℤ)) (G j)) = aeval (v ⟨i, ·⟩) (G j) := by simp only [comp_aeval_apply, aeval_X]
  let c : 𝒳.Chart := ⟨n, m • hyper i, fun s => F s.1 s.2, fun j => aeval (fun j => (.X ⟨i, j⟩ : 𝒳.Poly ℤ)) (G j), r, fun j => forms.homogeneous (p.1 j) fun j => forms.X_mem (⟨i, j⟩ : 𝒳.Var),
    fun o => by simpa only [val, e] using (p.on (o i)).1⟩
  have k (l) : LiesOnLine₂ (fun j => aeval v (aeval c.g (c.f ⟨l, j⟩))) (𝒳.map l (g y)) ∧ ∃ j, aeval v (aeval c.g (c.f ⟨l, j⟩)) ≠ 0 := by
    simpa only [c, comp_aeval_apply, aeval_X] using ((r l).on (p.on o).1).imp_right (· ((p.on o).2 (exists_ne h i) q) (s l))
  refine ⟨g y, c, ⟨(k · |>.2), ((p.on o).2 (exists_ne h i) q).imp fun j => (val v j).trans_ne⟩, fun l => ?_⟩
  obtain ⟨t, e⟩ : ∃ t, ∀ j, aeval v (aeval c.g (c.f ⟨l, j⟩)) = t * v ⟨l, j⟩ := (c.inverse h).2 l
  obtain ⟨o, j, z⟩ := k l
  exact o.mul t⁻¹ fun _ => by rw [e, inv_mul_cancel_left₀ (left_ne_zero_of_mul (e j ▸ z))]

theorem mem_points {v} : v ∈ 𝒳.points Qbar ↔ ∃ x, ∀ i, (∃ j, v ⟨i, j⟩ ≠ 0) ∧ LiesOnLine₂ (v ⟨i, ·⟩) (𝒳.map i x) :=
  ⟨fun h => (𝒳.exists_covers_rat h).imp fun _ ⟨_, _, o⟩ i => ⟨exists_ne h i, o i⟩,
    fun ⟨x, h⟩ => ⟨fun i => have ⟨j, n⟩ := (h i).1; ⟨⟨i, j⟩, rfl, n⟩, fun _ m => mem_ideal_on.1 m x v (h · |>.2)⟩⟩

theorem mem_ideal_of_points {f} (h : ∀ v ∈ 𝒳.points Qbar, aeval v f = 0) : f ∈ 𝒳.ideal := mem_ideal.2 fun x t => by
  have e (t : 𝒳.ι → Qbar) : eval t (aeval (fun s : 𝒳.Var => .X s.1 * C (𝒳.coords x s)) f) = aeval (fun s => t s.1 * 𝒳.coords x s) f := by simp [Weil.map_aeval_int, -map_aeval]
  rw [← e, MvPolynomial.funext_set (p := aeval _ f) (q := 0) (fun _ => {0}ᶜ) (fun _ => (Set.finite_singleton _).infinite_compl), map_zero]
  exact fun t n => (e t).trans (h _ (𝒳.mem_points.2 ⟨x, fun i => ⟨(exists_rep (𝒳.map i x)).imp fun _ => mul_ne_zero (n i trivial), t i, fun _ => rfl⟩⟩))

theorem mem_idealOver [IsAlgClosed K] {f} : f ∈ 𝒳.idealOver K ↔ ∀ v ∈ 𝒳.points K, eval v f = 0 := by
  refine ⟨fun m v h => Ideal.map_le_iff_le_comap (K := RingHom.ker (eval v)) |>.2 (fun g m => (eval_map ..).trans (h.2 g m)) m, fun h => ?_⟩
  refine Ideal.map_le_iff_le_comap.2 (fun g k => ?_) (mem_map_of_conj (AlgebraicClosure.isAlgebraic ℚ) (V := 𝒳.points Qbar) fun v m σ =>
    h _ ⟨by simpa using m.1, fun p k => by rw [← Weil.map_aeval_int σ, m.2 p k, map_zero]⟩)
  obtain ⟨c, z, G, q⟩ := exists_multiple fun _ : Unit => g
  refine ((𝒳.idealOver K).restrictScalars K).smul_mem_iff (Int.cast_ne_zero (α := K).2 z) |>.1 (Set.mem_of_eq_of_mem ?_
    (Ideal.mem_map_of_mem (MvPolynomial.map (Int.castRingHom K)) (I := 𝒳.ideal) (x := G ()) (𝒳.mem_ideal_of_points fun v m => ?_)))
  · rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← q (), MvPolynomial.map_map]; congr 2; exact Subsingleton.elim ..
  rw [← aeval_map_algebraMap ℚ, q, map_zsmul]; exact smul_eq_zero_of_right c (k v m)

variable (V : Variety Qbar) {m : Bool} [e : Embedded V (X.blocks m)]

end Arakelov.Statement.Model
