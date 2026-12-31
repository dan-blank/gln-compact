import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.BaseChains
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.BaseJets
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.GermModule

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Graph (Meets)

variable {L : Lin} [World L] [Arith L]

section
variable {F : CoverField L} {𝓣 : F.Two} {G : Set (Op F.lin)} {P₀ P : Type} {d : ℕ} [Meets 1 P₀] [Divisors P] {W : Counted P₀} {H : Marked F W} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 G}
  {A : W.Atlas} {X : Summit.Model P d} {π} {f : A.model.Lower X π} {Y : X.Over} (h : IsBase H B A) (U : ConstantCompositum (toFn H f Y)) (Λ : (thin U.change B).Layout)
  {K : (convex P).Convex} (dom : ∀ v, π (poles H v) ∈ Deg K)

variable (H) in
theorem poles_whole (i j : ℕ) : poles H (i, j) = zerosOf H (i, j) + (W.val · (i • H.half 0 + j • H.half 1)) := funext fun p => by
  simp [poles, zerosOf]; linear_combination i * max_zero_sub_max_neg_zero_eq_self (W.val p (H.half 0)) + j * max_zero_sub_max_neg_zero_eq_self (W.val p (H.half 1))

include h in
theorem exists_degree {Φ} (c : IsConvex Φ) : ∃ e, Slant A.model Φ (zerosOf H (1, 0)) (zerosOf H (0, 1)) e := by
  obtain ⟨n, m⟩ := h.units
  refine exists_slant rfl ⟨n, -⟨_, m 0⟩, by simp [zerosOf]⟩ ⟨n, -⟨_, m 1⟩, by simp [zerosOf]⟩ (h.big.trans_eq ?_) c
  have := congrArg FormsAsCovers.Graph.cl (poles_whole H 1 1)
  rw [FormsAsCovers.Graph.cl.map_add, FormsAsCovers.Graph.cl_unit ((W.mem_units _).2 ⟨_, rfl⟩), add_zero, Nat.cast_one] at this
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact congrArg (fun x => FormsAsCovers.Graph.deg (x ^ 2) / _) this

theorem isLeg_deg_fst_and_snd : IsLeg X ((h.baseComparison₂ U Λ dom).deg (1, 0)).1 ∧ IsLeg X ((h.baseComparison₂ U Λ dom).deg (0, 1)).1 := by
  obtain ⟨n, m⟩ := h.units
  refine ⟨⟨n, f.exp n ⟨_, m 0⟩, ?_⟩, n, f.exp n ⟨_, m 1⟩, ?_⟩ <;> rw [f.val] <;> ext p <;> change _ = π _ p <;> obtain ⟨_, k⟩ | k := f.isPull.1 p <;> simp [k, poles] <;> rfl

theorem areLegs_of_eq_zerosOf {z z' : Deg K} (e : z.1 = π (zerosOf H (1, 0)) ∧ z'.1 = π (zerosOf H (0, 1))) : AreLegs z z' (h.baseComparison₂ U Λ dom) := fun i j => by
  obtain ⟨n, m⟩ := h.units
  refine ⟨n, f.exp n ⟨_, add_mem (nsmul_mem (m 0) i) (nsmul_mem (m 1) j)⟩, (f.val ..).trans (funext fun p => ?_)⟩
  change π (W.val · (i • H.half 0 + j • H.half 1)) p = π (poles H _) p - (i • z.1 p + j • z'.1 p)
  rw [poles_whole, e.1, e.2]
  obtain ⟨_, k⟩ | k := f.isPull.1 p <;> simp [k, zerosOf]

end

open Far.Wild.Base (chained)

variable {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S₀ S : Total.Surface L n} {T₀ : Total 𝓖 𝓗 S₀} {T : Total 𝓖 𝓗 S} (g : T₀.Hom T) {a : T₀.IsFull} (b : T.IsFull)
  {H : Marked S₀.F (T₀.toBase a).counted} {ρ} (scale : H.Scales a.holds ρ)

include scale

local notation "𝐩" => plane (fast (chainOf (chained T₀ a))) (slow (chainOf (chained T₀ a)))

theorem zerosOf_eq (v : ℝ × ℝ) : zerosOf H v = lowering a (𝐩 ((ρ 0 * Real.log 2 * fdeg (Graph.base n), ρ 1 * Real.log 2) * v)) := by
  have l := (isAbove_of (ℓ := .id) a (follows_comp id) fun ψ => ((T₀.toBase a).counted.mem_units _).2 ⟨ψ, rfl⟩).poles
  have z (j) (x : ℝ) : max (-(ρ j * x)) 0 = ρ j * max (-x) 0 := by rw [mul_max_of_nonneg _ _ (Rat.cast_nonneg.2 (scale.pos j).le), mul_zero, mul_neg]
  have := FormsAsCovers.Cover.Link.field_degree_pos (n := Graph.base n)
  replace l : lowering a (fast (chainOf _)) = fast (chainOf _) ∧ lowering a (slow (chainOf _)) = slow (chainOf _) := l
  ext p
  obtain ⟨x, y⟩ := zeros_half a p
  simp only [zerosOf, plane_apply, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, map_add, map_smul, Pi.add_apply, Pi.smul_apply, Pi.sup_apply, Pi.zero_apply,
    map_neg, scale.half, Val.map_rat, z, x, y]
  rw [l.1, l.2]; simp [fast, slow]; field_simp

end FormsAsCovers.Summit.Fibres.Finer
