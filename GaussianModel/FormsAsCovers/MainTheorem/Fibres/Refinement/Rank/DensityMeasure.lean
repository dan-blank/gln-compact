import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Rank.LengthComparison

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand Grand.Variety Filter Topology Products Products.Rough Prime.Yoneda
open Grand.Limit (Divisors IsConvex)
open Model.Over (Flat)
open FormsAsCovers.Summit.Prime (many)
open Transport (IsAmple)

variable {P F Ω C ι : Type} [OpField F] [OpField Ω] [OpField C] [Divisors P] {d : ℕ} [NeZero d] {𝕏 : Summit.Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {J : Site ↪ Site}
  {b h o Φ z z' : Deg H} {a e r ε η : ℝ} {q : ℕ} {E : 𝕐.Sheaf H} {L : Flat fun _ => E.M} [Consts 𝕐.C F] [Serves 𝕐.C F] {S : Exchange 𝕐.C F} {T : NearSectionPair H S} {φ : F →ₒ Ω}
  {W : Plane S φ T.reserved} {B : Prime.Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {k : Deg H → ℕ} {R : ∀ a : Deg H, IsConvex a.1 → N.Row L (a + o) (k a)} {j : C →+* Up W.E}
  {𝒰 : Ultrafilter ι} {m p : ι → ℝ} {τ : ι → Transport.Test H} {y : Fin (d + 1) → Subring.center 𝕐.Ring}

variable (d) in
abbrev longCount : ℕ := Generic.reach d + 1 + bareCount d

variable (d q) in
def measureCount : ℕ := q + Generic.reach d + slantCount d (longCount d) + (d + 1)

variable (d) in
def nearCostConst₂ : ℝ := bracketCostConstant d * (3 * Generic.reach d ^ 2 + 1)

variable (d) in
def densityValueCostConstant : ℝ := 1 + 4 * longTwistFlawConstantCost d (longCount d) * (1 + 6 * 2 ^ (d + 1))

variable (d) in
def densityMeasureCostConstant : ℝ := 150 * nearCostConst₂ d + 2 * bracketCostConstant d * densityValueCostConstant d

theorem bracketCostConstant_nonneg : 0 ≤ bracketCostConstant d := by unfold bracketCostConstant; positivity

theorem ex_sups {M : Type} [AddCommGroup M] [Module Fᵐᵒᵖ M] [Finite' F M] (K U V : Submodule Fᵐᵒᵖ M) : ex V U + ex (K ⊔ V) (K ⊔ U) - 2 * ex V (K ⊔ U) ≤ ex K U := by
  have := dim_submodule_mono (sup_le_sup_left (le_sup_right (a := K) (b := U)) V)
  rw [ex_eq' V, ex_eq' V, ex_eq' K, ex_eq' (K ⊔ V), show K ⊔ V ⊔ (K ⊔ U) = V ⊔ (K ⊔ U) by order]; linarith

theorem eventually_torsion (ray : IsRay 𝒰 m p) (fit : IsFit L T) (legs : AreLegs z z' T) (ch : IsConvex h.1) (c : IsConvex b.1) {u v : ι → ℕ} (whole : ∀ i, m i + p i = u i ∧ m i = v i) (pos : 0 < η)
    {t : ℕ} (one : 0 < t) : ∀ᶠ i in 𝒰, ray.weight i * dm ((torsion J L T).1 (t • long h 0 z z' m p i + b)) ≤ η := by
  obtain ⟨⟨x, w⟩, k⟩ := eventually_atTop.1 ((fit.null (a := t • h + b) (Divisors.add_mem (many ch t) c)).eventually_le_const (by positivity : 0 < η / (2 * t ^ 2)))
  refine (ray.eventually (q := fun m p => (x : ℝ) ⊔ w ≤ m ∧ m ≤ p) ((eventually_ge_atTop _).mono fun m l => (eventually_ge_atTop m).mono fun _ => .intro l)).mono fun i ⟨big, le⟩ => ?_
  obtain ⟨⟨_, _, same⟩, ⟨e₁, e₂⟩, m0, p0⟩ := And.intro (legs (t * u i) (t * v i)) (And.intro (whole i) (ray.pos i))
  specialize k (t * u i, t * v i) ⟨le_mul_of_one_le_of_le one (Nat.cast_le.1 ((le_of_max_le_left big).trans (by linarith))), le_mul_of_one_le_of_le one (Nat.cast_le.1 ((le_of_max_le_right big).trans e₂.le))⟩
  dsimp only at k
  rw [Nat.cast_mul, Nat.cast_mul, ← e₁, ← e₂, div_le_iff₀ (by positivity)] at k
  refine ray.le_iff.2 (le_of_eq_of_le (dim_eq_of_unit_twist (b := t • h + b + T.deg (Prime.Yoneda.whole (t * u i, t * v i))) _ (same.trans (by ext; simp [twists, whole_apply, ← e₁, ← e₂]; ring))) (k.trans ?_))
  nth_grw 1 [le]; exact le_of_eq (by field_simp; ring)

variable (h Φ z z' e W R j y) in
structure IsAdmissibleSetting : Prop where
  holds : Sites.Holds W R j
  pencils : W.HasPencils
  rows : ∀ b : Deg H, IsConvex b.1 → T.Ample L (b + o)
  start : IsConvex o.1
  fit : IsFit L T
  slant : Slant 𝕏 Φ.1 z.1 z'.1 e
  small : e ≤ 2
  legs : AreLegs z z' T
  pole : ∃ k : ℕ, ∃ s ∈ 𝕐.all.sec (twists Φ z z' (-1, k, k)), IsUnit s
  ample : IsAmple (𝕐.all.rich H) h
  low : ∀ v, ∀ t > 0, 𝕐.all.sec ↑(T.deg v - t • h) = ⊥
  divides : Lat.Divides 𝕐 y h (d • h.1)

namespace IsAdmissibleSetting
variable (bed : IsAdmissibleSetting h Φ z z' e W R j y) (ray : IsRay 𝒰 m p)

local notation "𝐧" => measureCount d q

include bed in
theorem round : IsConvex h.1 := bed.ample.nef

include bed ray in
theorem isAmple (i) : IsAmple (𝕐.all.rich H) (long h Φ z z' m p i) :=
  bed.ample.add (bed.slant.isConvex ⟨(ray.pos i).1.le, (add_pos (ray.pos i).1 (ray.pos i).2).le, (ray.pos i).1.le⟩)

def gap (Y X : Sites.Sub W R j) (t : ℕ) : ℝ := xs (Y.row (many bed.round t)) (X.row (many bed.round t))

variable (h o Φ z z' q τ) in
def _root_.FormsAsCovers.Summit.Fibres.Finer.FibreRefinement.IsTestValue (Y X : GradedSubmodules (moved (J.trans T.free) L)) (v : ℤˣ → ℝ) (η δ : ℝ) : Prop := ∀ ⦃ω⦄, Tendsto ω (𝓝[>] 0) (𝓝 0) → ∀ᶠ i in 𝒰,
  ∀ Q : Strong.Rounded 𝕐 (long h Φ z z' m p i) η ω, Mirrors Q (ray.weight i) (part Y) (part X) (q • h + o) → ∀ s : ℤˣ, |v s - (s : ℤ) * τ i Q.chi| ≤ δ

section
variable {σ} {X Y X' Y' : Sites.Sub W R j} {U V U' V' : GradedSubmodules (moved (J.trans T.free) L)}
  (rank : AreBrackets (hasRows_moved (J.trans T.free) L) (q • h + o) 𝒰 (bed.isAmple ray) ray.weight (part (torsion J L T)) τ (longCount d) (a * bracketCostConstant d) σ)
  (x : Shows ε (measureCount d q) U X bed.round) (w : Shows ε (measureCount d q) V Y bed.round) (low : torsion J L T ≤ U) (pos : 0 < ε)
include rank x w low pos

theorem near (x' : Shows ε 𝐧 U' X' bed.round) (w' : Shows ε 𝐧 V' Y' bed.round) (u : U ≤ U') (v : V ≤ V') (η0 : 0 ≤ η)
    (le : ∀ t ∈ Finset.Icc 1 𝐧, bed.gap Y X t + bed.gap Y' X' t - 2 * bed.gap Y X' t ≤ η) (s) : |σ s (part V) (part U) - σ s (part V') (part U')| ≤ a * nearCostConst₂ d * (η + 24 * ε) := by
  refine (rank.near s (X := part U) (Y := part V) (X' := part U') (Y' := part V') (η := (3 * Generic.reach d ^ 2 + 1) * (η + 24 * ε)) low u v (by positivity)
    ((Finset.Icc _ _).eventually_all.2 fun t l => ?_)).trans_eq (by rw [nearCostConst₂]; ring)
  rw [Finset.mem_Icc] at l
  have mem : q + t ∈ Finset.Icc 1 𝐧 := by rw [Finset.mem_Icc, measureCount]; omega
  have eq : (q + t) • h + o = q • h + o + t • h := by rw [add_nsmul, add_right_comm]
  have key {X Y : Sites.Sub W R j} {U V : GradedSubmodules (moved (J.trans T.free) L)} (x : Shows ε 𝐧 U X bed.round) (w : Shows ε 𝐧 V Y bed.round) (low : torsion J L T ≤ U) : ∃ r, |r - bed.gap Y X (q + t)| ≤ 6 * ε ∧
      Tendsto (fun i => ray.weight i * ex (V.1 (t • long h Φ z z' m p i + (q • h + o))) (U.1 _)) 𝒰 (𝓝 (r * (t ^ 2 * (1 + e)))) := by
    choose r rate using fun V : GradedSubmodules (moved (J.trans T.free) L) => exists_hasRate V bed.pencils bed.rows N.order (many bed.round (q + t))
    refine ⟨_, ?_, tendsto_gap ray bed.fit bed.slant bed.legs (K := torsion J L T) (fun _ _ => rfl) bed.pole (eq ▸ rate (V ⊔ U)) (eq ▸ rate U) low
      (eq ▸ Divisors.add_mem (many bed.round _) bed.start)⟩
    have h₁ := (rate (V ⊔ U)).abs_le bed.holds bed.pencils bed.rows (many bed.round _) (family_sup (V := V) (V' := U) ▸ (w _ mem).sup (x _ mem))
    have h₂ := (rate U).abs_le bed.holds bed.pencils bed.rows (many bed.round _) (x _ mem)
    grw [gap, relLength_eq_mass_sup_sub, sub_sub_sub_comm, abs_sub, h₁, h₂]; linarith only
  obtain ⟨⟨r₁, a₁, t₁⟩, ⟨r₂, a₂, t₂⟩, r₃, a₃, t₃⟩ := And.intro (key x w low) (And.intro (key x' w' (low.trans u)) (key x' w (low.trans u)))
  simp only [gauge_ex]
  refine ((t₁.add t₂).sub (t₃.const_mul 2)).eventually_le_const ?_
  have := bed.slant.nonneg
  refine lt_of_le_of_lt (b := (η + 24 * ε) * (Generic.reach d ^ 2 * (1 + 2))) ?_ (by linarith only [pos, η0])
  grw [← mul_assoc 2, ← add_mul, ← sub_mul, show r₁ + r₂ - 2 * r₃ ≤ η + 24 * ε by linarith only [le _ mem, le_of_abs_le a₁, le_of_abs_le a₂, neg_le_of_abs_le a₃], bed.small, l.2]

end

variable (q τ) in
structure IsDensity (C : ℝ) (ν : ℤˣ → Sites.Sub W R j → Sites.Sub W R j → ℝ) : Prop where
  add (s : ℤˣ) {X Y Z : {Z : Sites.Sub W R j // Z.IsSteady bed.round}} : X ≤ Y → Y ≤ Z → ν s Z X ≤ ν s Y X + ν s Z Y
  zero (s : ℤˣ) (X : Sites.Sub W R j) : ν s X X = 0
  near (s : ℤˣ) {X Y X' Y' : {Z : Sites.Sub W R j // Z.IsSteady bed.round}} {η : ℝ} : X ≤ Y → X' ≤ Y' → X ≤ X' → Y ≤ Y' → 0 ≤ η →
    (∀ t ∈ Finset.Icc 1 (measureCount d q), bed.gap Y X t + bed.gap Y' X' t - 2 * bed.gap Y X' t ≤ η) → |ν s Y X - ν s Y' X'| ≤ C * η
  close {X Y : {Z : Sites.Sub W R j // Z.IsSteady bed.round}} {η : ℝ} : X ≤ Y → 0 < η →
    (∀ t ∈ Finset.Icc 1 (measureCount d q), X.1.scalarKoszulHomology bed.round y t ≤ η ∧ Y.1.scalarKoszulHomology bed.round y t ≤ η) → |ν 1 Y X + ν (-1) Y X| ≤ C * η
  densityValue {X Y : {Z : Sites.Sub W R j // Z.IsSteady bed.round}} {η : ℝ} {D : Set Site} : X ≤ Y → 0 < η →
    (∀ t ∈ Finset.Icc 1 (measureCount d q), X.1.scalarKoszulHomology bed.round y t ≤ η ∧ Y.1.scalarKoszulHomology bed.round y t ≤ η) → D.Countable → ∃ J : Site ↪ Site, .range J ⊆ Dᶜ ∧
    ∀ U V : GradedSubmodules (moved (J.trans T.free) L), (∀ t ∈ Finset.Icc 1 (Generic.reach d), ∀ᶠ i in 𝒰, ray.weight i * ex ((torsion J L T).1 (t • long h Φ z z' m p i + (q • h + o))) (U.1 _) ≤ η) →
    U ≤ V → Shows η (measureCount d q) U X.1 bed.round → Shows η (measureCount d q) V Y.1 bed.round → IsTestValue h o Φ z z' q τ ray V U (ν · Y X) η (C * η)

end IsAdmissibleSetting
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
