import ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Towers
import ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound
import ArtinConjecture.SolubleLayers.TwistPolynomials.Unfolding
import ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs

noncomputable section

namespace ArtinSoluble.G.Can.BundledLayer
open R Charts Setting Matrix
open TwistRankBound (Sp)
attribute [local irreducible] Ctx.coef deg

variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {Q : Finset D.Probe} {χ : C.UnitValuedFunctions}
  {ι σ : Type} [Fintype ι] [DecidableEq ι] {w : ι → Place p} {c : ι → ι} {B L : BundledLayer D}

variable (C) in
theorem two_ne : (2 : C.κ) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq C.κ p]; exact D.p_ne_two)

variable (C) in
theorem exists_red : ∃ S : Sp C.Ω C.κ, ∀ a, S.R (C.inc a) (C.red a) :=
  Sp.of_spec (Spec.of_hom C.inc C.red (fun a h => by rw [(map_eq_zero_iff _ C.inc_injective).1 h, map_zero]) id)

variable (C) in
theorem exists_general (hc : Function.Involutive c) (en : enough (rk D D.K) ≤ Fintype.card {i // c i = i}) :
    ∃ U : Pair ι C.κ, IsUniv c (rk D D.K) U ∧ General (rk D D.K) U :=
  (exists_univ (two_ne C) hc _).imp fun _ h => ⟨h, h.general (two_ne C) hc (even_rk le_rfl) en⟩

theorem exists_skewPair (hw : Lines D D.K w c) (ps : C.Passes D.K χ w) (an : C.Anti D.K χ)
    (full : Full c (rk D D.K) (C.P D.K C.red χ w).uncurry) (en : enough (rk D D.K) ≤ Fintype.card {i // c i = i}) :
    ∃ (G : Pair ι C.Ω) (U : Pair ι C.κ), IsUniv c (rk D D.K) U ∧ SkewPair c (rk D D.K) G ∧ General (rk D D.K) G ∧
      Spec (ents G) (ents U) ∧ ∀ t, pminor (G t) = C.P D.K C.inc χ w t := by
  have hK := (K D).is
  have hc := hw.invol hK.isFld
  obtain ⟨U, hU, gen⟩ := exists_general C hc en
  have : IsLocalHom C.red := ⟨fun a h => (C.isUnit_iff a).2 h.ne_zero⟩
  obtain ⟨G, h1, h2, h3, h4⟩ := gen.exists_skew C.Ω C.red C.red_surjective hc hU.skew
    ((C.ample hK).inC hK hw (fun _ => inf_le_right) ps) (ps.fe hK.isFld hw an).2 (full U hU.toSkewPair)
  obtain ⟨S, hS⟩ := exists_red C
  rw [← Gauge.diff_pmap] at h3
  have sp : Spec (ents (Gauge.pmap C.inc G)) (ents U) := (S.spec fun x => hS (ents G x)).trans h4
  refine ⟨_, U, hU, ⟨fun t a b => ?_, h3⟩, gen.of_spec sp h3, sp, fun t => funext fun J => ?_⟩
  · simp [h2 t a b]
  · exact (congrFun (Gauge.polys_pmap C.inc G) (t, J)).trans (by rw [h1]; rfl)

variable (st : Step D B.U L.U) (h : L.Splits Q) (en : enough (rk D D.K) ≤ Q.card) {η : σ → C.UnitValuedFunctions}
  (fin : ∀ s, C.IsFin B.U (η s)) (ker : ∀ s, ∀ g ∈ B.U, η s g = 1 ↔ g ∈ L.U)
  (reg : ∀ χ, L.Up χ → ∀ s, C.Reg B.U (χ * η s) ∧ ∀ z, C.Through B.U (χ * η s) (B.pl Q z)) (e : Bool)

include st h en fin ker reg

end ArtinSoluble.G.Can.BundledLayer
