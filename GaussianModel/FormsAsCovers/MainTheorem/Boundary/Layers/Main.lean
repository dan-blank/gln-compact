import GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.ExactTest
import GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.Cones
import GaussianModel.FormsAsCovers.MainTheorem.ExactTests.StripCover

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Layers
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport Set
open Grand.Limit (Divisors IsConvex units)
open Fibres (strict lineTest)

variable {P : Type} [Divisors P] {d m j : ℕ} [NeZero d] {X : Summit.Model P d} {z V W G : P → ℝ} {B R δ p a : ℝ} {l : List (P → ℝ)}

def Factor.of {Q : Type} [Divisors Q] {ρ : P → Q} (pulls : Exact.Pulls ρ) {υ} (unit : υ ∈ units P) {ζ : Exact.Class Q} {z V H Z κ t b} (le : Exact.modelConstantsCost d ≤ κ)
    (convex : IsConvex H ∧ IsConvex Z) (dom : (FormsAsCovers.Near.Copy.whole _).Dominates Z (Exact.point (V ∘ Prod.fst) Prod.snd)) (exact : ζ.IsExact V H Z κ m b)
    (thin : ζ.IsThin V H Z κ) (deep : ζ.IsDeep z V t H Z κ m) (first : b ∈ Ioc 0 B) (second : (deep.lower le).walled.choose ≤ B) : Factor d m (z ∘ ρ) (V ∘ ρ) B :=
  have map : Exact.Pulls (Prod.map ρ (id : ℝ → ℝ)) := fun _ => Line.isConvex_map (pulls ·)
  ⟨ζ.pull ρ, υ, unit, H ∘ Prod.map ρ id, Z ∘ Prod.map ρ id, ⟨map convex.1, map convex.2⟩, map.dominates dom, ⟨b, first, (exact.lower le).pull pulls⟩,
    fun δ x R y ε e => (thin.lower le δ x R y ε e).imp fun _ => .imp_right <| .imp fun _ => .imp fun _ h Y _ _ s => by rw [Exact.Class.pull_pull]; exact h Y _ (map.comp s),
    _, second, fun j x R y => ((deep.lower le).walled.choose_spec j x R y).imp fun _ => .imp_right <| .imp fun _ => .imp fun _ h Y _ _ s => by
      rw [Exact.Class.pull_pull]; exact h Y _ (map.comp s)⟩

omit [NeZero d] in
theorem deep_of_subtype {I : Type} {l : Filter I} {s : Set I} {H : I → (convex P).Convex} {t : ∀ i, Test (H i)} {D h} (m : s ∈ l)
    (k : Deep X (l.comap ((↑) : s → I)) (t ·.1) (D ·.1) (h ·.1) a) : Deep X l t D h a := fun _ lim ε p =>
  let ⟨ι, _, b, θ, w, sum, k⟩ := k lim ε p; ⟨ι, _, b, θ, w, sum, by filter_upwards [eventually_comap.1 k, m] with i k m using k ⟨i, m⟩ rfl⟩

omit [Divisors P] in
def ends (l : List (P → ℝ)) : P → ℝ := (l.map (·⁺)).sum

omit [Divisors P] in
theorem ends_nonneg (l : List (P → ℝ)) : 0 ≤ ends l := List.sum_nonneg (by simp)

omit [Divisors P] in
theorem strict_eq (pos : 0 ≤ G) : ∀ l, strict G l = (G - ends l)⁺
  | [] => by simp [strict, ends, posPart_of_nonneg pos]
  | υ :: l => funext fun p => by
    have : 0 ≤ ends l p := ends_nonneg l p
    change max (strict G l p - max (υ p) 0) 0 = max (G p - (max (υ p) 0 + ends l p)) 0
    rw [show strict G l p = max (G p - ends l p) 0 from congrFun (strict_eq pos l) p]; grind

def Inside (z V W : P → ℝ) (l : List (P → ℝ)) (j : ℕ) : Prop := ∀ p, 0 < W p → W p ≤ V p ∧ W p ≤ V p - j * z p ∧ ∀ υ ∈ l, W p ≤ V p - υ p

omit [Divisors P] in
theorem Inside.strict (h : Inside z V G [] j) (pos : 0 ≤ G) (l) : Inside z V (strict G l) l j := fun p q => by
  have sum : 0 ≤ ends l p := ends_nonneg l p
  rw [strict_eq pos] at q ⊢
  replace q : 0 < G p - ends l p := posPart_pos_iff.1 q
  obtain ⟨a, b, -⟩ := h p (by linarith)
  rw [show (G - ends l)⁺ p = G p - ends l p from posPart_of_nonneg q.le]
  refine ⟨by linarith, by linarith, fun υ i => ?_⟩
  linarith [show υ p ≤ ends l p from (le_posPart υ).trans (List.single_le_sum (List.forall_mem_map.2 fun _ _ => posPart_nonneg _) _ (List.mem_map_of_mem i)) p]

namespace Family
variable {F : Family X} {t : F.Tests} {D : F.I → Set (P → ℝ)} {k : List (Factor d m z V B)}

theorem Nearly.on {s} (h : F.Nearly t s a) (small : F.Small D) (m : W ∈ F.base) (le : ∀ U ∈ s, W⁺ ≤ U⁺) : F.HasDeepNormOnLayer t D W a :=
  let ⟨x, x0, k⟩ := (eventually_dom (F.posPart m) (slight_pos d)).exists
  have pos := smul_nonneg x0.le (posPart_nonneg W)
  ⟨x, x0, .of_linear fun ε ε0 => (h ε ε0).imp fun _ h θ i => (h θ i).mono fun i h _ _ f => h f.thick fun U u => ⟨k.deg i, F.N i * x, smul_nonneg (F.pos i).le pos,
    (smul_smul ..).trans_le (smul_le_smul_of_nonneg_left (le U u) (mul_pos (F.pos i) x0).le), small.killedByEquation_of_isFine pos k f⟩⟩

theorem on_zero : F.HasDeepNormOnLayer t D 0 0 := ⟨1, one_pos, .of_linear fun ε _ => ⟨0, fun _ _ => .of_forall fun i Y E f => by
  obtain ⟨_, r⟩ := (frames d).2 (F.big i) (F.ample i) Y
  have := size_nonneg (F.h i) E; have := price_one_le_frameConstant d
  have zero := (Frame.killedByEquation_iff le_rfl).2 (r.kills (Z := 0) (small_insert (Z := 0) (D := ∅) nofun le_rfl (.zero ((F.ample i).smul (by positivity)).nef)) (f.fewer (by simp)) (.inl rfl))
  rw [Frame.KilledByEquation, Tests.Cox.form_zero] at zero
  rw [(additive_value _).zero (FinPart.isZero_iff.2 ((Tests.Mods.avoids_one _).isZero (Tests.Mods.nil_of_kills zero)))]
  simp; positivity⟩⟩

variable (d) in
def singleCutConstant : ℝ := 2 * price d ^ 3

variable (d) in
theorem one_le_singleCutConstant : 1 ≤ singleCutConstant d := one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ (price_one_le_frameConstant d))

theorem Small.ends (s : F.Small D) (m : W ∈ F.base) (a0 : 0 ≤ a) : ∀ {l : List (P → ℝ)}, (∀ υ ∈ l, υ ∈ F.base ∧ F.HasDeepNormOnLayer t D (W ⊓ υ) a) →
    Layers.ends l ∈ F.base ∧ F.HasDeepNormOnLayer t D (W ⊓ Layers.ends l) (singleCutConstant d ^ l.length * a)
  | [], _ => ⟨zero_mem _, (s.on on_zero (inf_mem m (zero_mem _)) 0 (by simp)).mono (by simpa)⟩
  | υ :: l, h => by
    obtain ⟨⟨mem, first⟩, rest⟩ := List.forall_mem_cons.1 h
    obtain ⟨old, rest⟩ := s.ends m a0 rest
    have := one_le_singleCutConstant d
    refine ⟨add_mem (F.posPart mem) old, (s.on (s.union (first.mono (le_mul_of_one_le_left a0 (one_le_pow₀ this))) rest (by positivity) (inf_mem m mem) (inf_mem m old))
      (inf_mem m (add_mem (F.posPart mem) old)) 1 fun p => ?_).mono (by simp [pow_succ', singleCutConstant, mul_assoc])⟩
    have : 0 ≤ Layers.ends l p := ends_nonneg l p
    simp only [posPart_def]; dsimp; grind

variable (k l R p j) in
def wallNormBoundLeak : ℝ := singleCutConstant d ^ (l.length + k.length) * ((B * R ^ (m + 1) / p) ^ (l.length + k.length + 1) * Real.exp (-j / 4))

theorem wallNormBoundLeak_nonneg (B0 : 0 ≤ B) (R0 : 0 ≤ R) (p0 : 0 < p) : 0 ≤ wallNormBoundLeak j R p l k := by have := one_le_singleCutConstant d; unfold wallNormBoundLeak; positivity

namespace IsExact
variable (h : F.IsExact k l R δ) (fits : F.Fits k l R 1 p) (s : F.Small D) (base : ∀ υ ∈ lines k l, υ ∈ F.base) (B0 : 0 ≤ B) (R0 : 0 ≤ R) (j1 : 1 ≤ j)
  (mem : W ∈ F.base) (inside : Inside z V W (lines k l) j)
include h fits s base B0 R0 j1 mem inside

theorem walls : ends (lines k l) ∈ F.base ∧ F.HasDeepNormOnLayer (F.exact k l 1) D (W ⊓ ends (lines k l)) (wallNormBoundLeak j R p l k) := by
  have := fits.1.1
  refine (s.ends mem (by positivity) fun υ i => ⟨base υ i, (h.wall fits j j1 υ i).on s (inf_mem mem (base υ i)) ?_⟩).imp_right (·.mono (by simp [wallNormBoundLeak, add_comm]))
  rintro _ rfl p
  have := fun q => (inside p q).2.imp_right (· υ i)
  simp only [posPart_def, Layers.wall, Pi.sup_apply, Pi.inf_apply, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul (α := ℝ), Pi.zero_apply]; grind only [min_def, max_def]

end IsExact

theorem Fits.mono {q} (f : F.Fits k l R δ q) (m : p ∈ Ioc 0 q) (δ0 : 0 ≤ δ) : F.Fits k l R δ p := ⟨⟨m.1, m.2.trans f.1.2⟩, fun x j i => ⟨(f.2 x j i).1, by
  unfold IsConvex
  convert Divisors.add_mem (f.2 x j i).2 (Divisors.smul_mem (mul_nonneg δ0 (mul_nonneg (sub_nonneg.2 m.2) (F.pos i).le)) (x.pulls δ x.convex.2)) using 1; module⟩,
  fun υ j => (f.3 υ j).mono (inv_anti₀ m.1 m.2)⟩

end Family
end FormsAsCovers.Summit.Layers
