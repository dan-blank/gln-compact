import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.EndpointIndependence
import GaussianModel.FormsAsCovers.MainTheorem.Model.Line.Volume

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.ExactTestTheory

open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Robustness.Hodge
open Grand.Limit (Divisors IsConvex majorant majorant_pos units)
open FormsAsCovers.Near.Copy (whole)
open Fibres (polars)
open FormsAsCovers.Summit.Exact (Class modelConstantsCost point Pulls)

variable {P Q I : Type} [Divisors P] [Divisors Q] {d m : ℕ} [NeZero d] {X : Summit.Model Q d} {H : (convex Q).Convex} {Z U : P × ℝ → ℝ} {c : ℝ}

def IsSloped (Z : P × ℝ → ℝ) (c : ℝ) : Prop := 0 ≤ c ∧ ∀ x, |Z x - Z (x.1, 0)| ≤ c * |x.2|

theorem eventually_sloped (h : IsConvex Z) : ∀ᶠ c in atTop, IsSloped Z c := by
  obtain ⟨M, le⟩ := Divisors.exists_le h
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (M + 1)] with c c0 big
  suffices ∀ p a b, Z (p, a) - Z (p, b) ≤ c * |a - b| from ⟨c0, fun x => abs_sub_le_iff.2 ⟨by simpa using this x.1 x.2 0, by simpa using this x.1 0 x.2⟩⟩
  refine fun p a b => le_of_forall_pos_le_add fun δ z => ?_
  obtain ⟨ε, ⟨small, one⟩, pos⟩ := ((((Tendsto.mul_const (majorant (p, a) + majorant (p, b)) tendsto_id).eventually_le_const ((zero_mul _).trans_lt z)).and
    (eventually_le_nhds one_pos)).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨ι, _, _, A, s, -, net⟩ := Line.exists_net h ε pos
  obtain ⟨i, top⟩ := net.ge (p, a)
  have key υ : s i * υ ≤ c * |υ| + ((M + 1) * majorant p - A i p) := by
    have x := net.le i (p, υ); have y := le_of_abs_le (le (p, υ)); have := mul_le_of_le_one_left (majorant_pos (p, υ)).le one
    rw [Line.majorant_eq] at x y this; dsimp at x y this; nlinarith [abs_nonneg υ]
  have : s i * (a - b) - c * |a - b| ≤ 0 := Line.nonpos_of_bounded (c := (M + 1) * majorant p - A i p) fun υ z => by
    have := key ((a - b) * υ); rw [abs_mul, abs_of_nonneg z] at this; linarith
  have := net.le i (p, b)
  dsimp at *; linarith

def half (Z : P × ℝ → ℝ) (c : ℝ) (x : P × ℝ) : ℝ := max (Z x) (Z (x.1, 0) + c * x.2)

theorem half_mem {x o t : ℝ} (p : 0 ≤ c) (l : |x - o| ≤ c * |t|) : max x (o + c * t) - x ∈ Set.Icc 0 (2 * c * max (1 * t) 0) ∧
    o + 1 / 2 * (2 * c * max (1 * t) 0 + 2 * c * max (-1 * t) 0) - max x (o + c * t) ∈ Set.Icc 0 (2 * c * max (-1 * t) 0) := by
  rw [← abs_of_nonneg p, ← abs_mul] at l
  simp only [mul_assoc, mul_max_of_nonneg _ _ p, one_mul, neg_mul, mul_neg, mul_zero, Set.mem_Icc]
  generalize c * t = s at l; grind

structure IsSlender (X : Summit.Model Q d) (σ : Q → P × ℝ) (Z : P × ℝ → ℝ) (c K : ℝ) (h Z' : Deg H) (N : I → ℝ) (𝒵 : I → Set (Q → ℝ)) : Prop where
  one (i : I) : 1 ≤ N i
  ample : IsAmple (X.self.all.rich H) h
  round : IsConvex (K • Z'.1 - half Z c ∘ σ - Z ∘ σ)
  flat : IsConvex fun y => Z'.1 y - (Z ((σ y).1, 0) + 2 * c * |(σ y).2|)
  small (i : I) (g : Deg H) : g.1 ∈ 𝒵 i → Dom (X.self.all.rich H) (h + N i • Z') g

def IsEnd (H : (convex Q).Convex) (υ : Q → ℝ) (𝒵 𝒵' : I → Set (Q → ℝ)) : Prop := 𝒵 ≤ 𝒵' ∧ ((∀ i, Has H (𝒵' i) υ) ∨ ∀ i, Has H (𝒵' i) (-υ))

variable {ζ : Class P} {z V : P → ℝ} {σ : Q → P × ℝ} {B R Δ : ℝ}

variable (d ζ z V U Z σ m) in
structure HasEnds : Prop where
  walled : ∃ B, ζ.IsSmallOnWall z V U Z (modelConstantsCost d) m B
  valid : (ζ.pull (σ · |>.1)).IsValid m
  pulls : Pulls σ
  unit : (σ · |>.2) ∈ units Q
  convex : IsConvex U ∧ IsConvex Z
  dom : (whole _).Dominates Z (point (V ∘ Prod.fst) Prod.snd)
  div : (fun y => V (σ y).1) ∈ (whole Q).Div ∧ (fun y => z (σ y).1) ∈ (whole Q).Div

theorem above {h p : Deg H} {N : ℝ} {u v} (am : IsAmple (X.self.all.rich H) h) (k : IsConvex (p.1 - h.1 - N • v)) (c : IsConvex v) (one : 1 ≤ N) (R1 : 1 ≤ R) (e : IsConvex (R • h.1 - u)) :
    IsAmple (X.self.all.rich H) p ∧ IsConvex (R • p.1 - u) ∧ IsConvex (p.1 - N • v) :=
  have : IsConvex (p - h).1 := (k.add (c.const_mul (zero_le_one.trans one))).congr fun _ => by simp
  ⟨add_sub_cancel h p ▸ am.add this, (e.add (this.const_mul (zero_le_one.trans R1))).congr fun _ => by dsimp; ring, (k.add am.nef).congr fun _ => by dsimp; ring⟩

theorem HasEnds.eventually (k : HasEnds d m Z U ζ z V σ) (R1 : 1 ≤ R) (pos : 0 < Δ) : ∀ᶠ j in atTop, ∀ᶠ H in polars Q, ∀ {X : Summit.Model Q d} {I : Type} {l : Filter I} {p : I → Deg H} {N 𝒵 𝒵'},
    Tendsto N l atTop → (∀ᶠ i in l, Has H (𝒵 i) (strict z V j ∘ σ)) → IsEnd H (σ · |>.2) 𝒵 𝒵' →
    (∀ i, IsAmple (X.self.all.rich H) (p i) ∧ IsConvex (R • (p i).1 - U ∘ σ) ∧ IsConvex ((p i).1 - N i • Z ∘ σ)) →
    ∃ a ≤ Δ, AreLinear X l p N 𝒵' ((ζ.pull (σ · |>.1)).poly (point (V ∘ Prod.fst) Prod.snd ∘ σ)) a := by
  obtain ⟨B, walled⟩ := k.walled
  have := (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_div_const four_pos)).const_mul (B * R ^ (m + 1))
  filter_upwards [eventually_ge_atTop 1, this.eventually_le_const ((mul_zero _).trans_lt pos)] with j j1 small
  filter_upwards [eventually_wall walled k.pulls k.convex.1 k.convex.2 k.dom k.div.1 k.div.2 j1 R1, eventually_pole (d := d) k.valid k.div.1 k.unit] with H wall pole X I l p N 𝒵 𝒵' top has e fits
  obtain ⟨sub, e | e⟩ := e
  · exact ⟨_, small, wall X top (has.mono fun i h => ⟨(fits i).1, (fits i).2.1, (fits i).2.2, e i, h.imp fun _ => .imp_left (sub i ·)⟩)⟩
  · exact ⟨_, pos.le, pole X ((top.eventually_gt_atTop 0).mono fun i z => ⟨z, (fits i).1, e i⟩)⟩

theorem polars_le : polars Q ≤ Summit.Exact.polarisations Q :=
  le_countableGenerate_iff_of_countableInterFilter.2 (Set.forall_mem_image.2 fun _ c => Fibres.polars_mem (Tests.Space.mem_div (Y := convex Q) c))

end FormsAsCovers.Summit.Robustness.ExactTestTheory
