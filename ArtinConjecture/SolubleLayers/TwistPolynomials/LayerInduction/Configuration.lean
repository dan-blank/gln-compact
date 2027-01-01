import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.RankAlgebra
import ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MeasureHypotheses
import ArtinConjecture.SolubleLayers.Lagrangians.Identities
import ArtinConjecture.SolubleLayers.TwistPolynomials.FieldOfValues
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import ArtinConjecture.SolubleLayers.Algebra.Normality.LocalCompletion
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import ArtinConjecture.SolubleLayers.TwistPolynomials.Characters
import ArtinConjecture.SolubleLayers.TwistPolynomials.Congruences
import ArtinConjecture.SolubleLayers.TwistPolynomials.ArtinFormalism
import ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.Torus
import ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.Twists
import ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.TwistedPoints
import ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.DualNumbers
import ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.UnitMeasures
noncomputable section
namespace ArtinSoluble.G.LayerInduction
open Sum
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {C : Ctx D} {L L' : LimitField p} {B Δ : Type} [CommGroup Δ] [Fintype Δ]
  {u v : Place p} {w : B → Place p} {cB : B → B}

theorem mem_iff {K : Subgroup (𝔾 p)} : u ∈ v.prime K ↔ u.prime K = v.prime K := ⟨Place.prime_eq_of_mem, fun h => h ▸ u.mem_prime_self K⟩

theorem idx_eq (h : Distinct L w) {i j} (hi : u ∈ (w i).prime L) (hj : u ∈ (w j).prime L) : i = j :=
  h i j (mem_iff.2 ((mem_iff.1 hj).symm.trans (mem_iff.1 hi)))

variable (D L L' Δ) in
structure Gal where
  lay : IsLayer D L
  lay' : IsLayer D L'
  step : Step D L L'
  θ : L.toSubgroup →* Δ
  γ : Δ → L.toSubgroup
  ker : ∀ x, θ x = 1 ↔ x.1 ∈ L'
  sec : ∀ k, θ (γ k) = k
  card : Fintype.card Δ = L'.toSubgroup.relIndex L
  prime : (Fintype.card Δ).Prime

namespace Gal
variable (Q : Gal D L L' Δ)
include Q

def up (w : B → Place p) (x : B × Δ) : Place p := (Q.γ x.2).1 • w x.1

theorem free (h : v.Split D.K L') : v.Split L L' := fun _ hx => h ⟨hx.1, Q.lay.isFld.reached.le_K hx.2⟩

theorem mem_up (x : L.toSubgroup) (q) : x.1 • w q ∈ (Q.up w (q, Q.θ x)).prime L' :=
  ⟨_, (Q.ker (x * (Q.γ (Q.θ x))⁻¹)).1 (by simp [Q.sec]), by simp [up, mul_smul]⟩

theorem above (h : Distinct L w) (sp : ∀ i, (w i).Split D.K L') : Over L L' w (Q.up w) Prod.fst := by
  have mem : ∀ a, Q.up w a ∈ (w a.1).prime L := fun a => ⟨_, (Q.γ _).2, rfl⟩
  refine ⟨h, ?_, mem, fun i v ⟨g, hg, e⟩ => ⟨_, e ▸ Q.mem_up ⟨g, hg⟩ i⟩⟩
  rintro ⟨q, k⟩ ⟨q', l⟩ ⟨g, hg, e⟩
  have hL := Q.step.galois.le hg
  obtain rfl : q = q' := idx_eq h (mem_iff.1 (mem (q, k)) ▸ ⟨g, hL, e⟩) (mem (q', l))
  have := (Q.ker ((Q.γ l)⁻¹ * ⟨g, hL⟩ * Q.γ k)).2 (Q.free (sp q) ⟨Place.mem_D.2 (by simpa [mul_smul, inv_smul_eq_iff, up] using e), Subtype.prop _⟩)
  rw [map_mul, map_mul, (Q.ker ⟨g, hL⟩).2 hg, map_inv, Q.sec, Q.sec, mul_one, inv_mul_eq_one] at this
  rw [this]

theorem hub (h : deg L L' v = L'.toSubgroup.relIndex L) {g} (hg : g ∈ L) : ∃ x ∈ L', ∃ d ∈ v.D, d ∈ L ∧ x * d = g := by
  let f := Q.θ.comp (Subgroup.inclusion (inf_le_right (a := v.D)))
  obtain ⟨d, hd⟩ := MonoidHom.range_eq_top.1 (f.range.eq_top_of_card_eq (by
    rw [← Subgroup.index_ker, Nat.card_eq_fintype_card, Q.card, ← h]
    exact congrArg Subgroup.index (Subgroup.ext fun x => Q.ker _))) (Q.θ ⟨g, hg⟩)
  exact ⟨_, (Q.ker (⟨g, hg⟩ / ⟨d, d.2.2⟩)).1 (by rw [map_div, div_eq_one]; exact hd.symm), d, d.2.1, d.2.2, by simp⟩

end Gal

variable [Fintype B] [DecidableEq B] [DecidableEq Δ]

structure TwistConfiguration (C : Ctx D) (Q : Gal D L L' Δ) (w : B → Place p) (cB : B → B) where
  Z : Type
  σ : Type
  [fZ : Fintype Z]
  [dZ : DecidableEq Z]
  [fσ : Fintype σ]
  [dσ : DecidableEq σ]
  z : Z → Place p
  cZ : Z → Z
  c : B × Δ → B × Δ
  χ : C.UnitValuedFunctions
  η : σ → C.UnitValuedFunctions
  s₀ : σ
  triv : η s₀ = 1
  big : 8 * Fintype.card B ^ 2 + 5 ≤ Fintype.card Z
  ne : ∀ y, cZ y ≠ y
  sp : ∀ i, (w i).Split D.K L'
  hz : ∀ y, D.Good (z y) ∧ New (Set.range w) (z y) ∧ (z y).Split D.K L ∧ deg L L' (z y) = L'.toSubgroup.relIndex L
  lw : Lines D L w cB
  lz : Lines D L z cZ
  lw' : Lines D L' (Q.up w) c
  lines : Lines D L (Sum.elim w z) (Sum.map cB cZ)
  lines' : Lines D L' (Sum.elim (Q.up w) z) (Sum.map c cZ)
  cover : Cover c cB Prod.fst (Fintype.card Δ)
  nice : C.Nice L χ (Sum.elim w z)
  isArtinSituation : C.IsArtinFormalismSituation L L' η χ (Sum.elim w z) (Sum.elim (Q.up w) z) (Sum.map Prod.fst id)
  full : Full (Sum.map cB cZ) (rk D L) (C.P L C.red χ (Sum.elim w z)).uncurry
  alt : Fintype.card Δ = p ∨ Fintype.card Δ = 2 ∧ ∃ s, s₀ ≠ s ∧ Finset.univ = {s₀, s} ∧ Full cB (rk D L) (C.P L C.red (χ * η s) w).uncurry

attribute [instance] TwistConfiguration.fZ TwistConfiguration.dZ TwistConfiguration.fσ TwistConfiguration.dσ

namespace TwistConfiguration
variable {Q : Gal D L L' Δ} (X : TwistConfiguration C Q w cB)

theorem down {A : Type} [CommRing A] (s) (u : B → A) (t : X.Z → A) : C.down L L' (X.χ * X.η s) (Sum.elim w X.z) (Sum.elim u t) =
    Sum.elim u (if s = X.s₀ then fun y => Fintype.card Δ * t y else 0) := by
  have du := X.isArtinSituation.dual
  ext i
  have h := (X.nice.through i).mul_iff Q.step.lower.reached.le_K (du.isFin s).1
  obtain q | y := i
  · rw [Ctx.down, if_pos (h.2 fun g h1 h2 => du.triv s g (Q.free (X.sp q) ⟨h1, h2⟩))]
    simp [deg, Subgroup.relIndex_eq_one.2 (Q.free (X.sp q))]
  by_cases e : s = X.s₀
  · rw [Ctx.down, if_pos (h.2 (by simp [e, X.triv]))]; simp [e, X.hz, Q.card]
  rw [Ctx.down, if_neg e, if_neg]; rfl
  refine fun th => e (du.inj _ _ fun g hg => ?_)
  obtain ⟨x, hx, d, h1, h2, rfl⟩ := Q.hub (X.hz y).2.2.2 hg
  rw [du.mul s x (du.le hx) d h2, du.triv s x hx, h.1 th d h1 h2]; simp [X.triv]

end TwistConfiguration
end ArtinSoluble.G.LayerInduction
