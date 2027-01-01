import Functoriality.SmallRank.HeckeAlgebras.DegreeShiftingUnramified.Main
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.SplitPrimes

/-! Degree shifting at a completely split prime is the case of residue degree one of degree shifting at an unramified prime. -/

open CharactersWithLocalConditions LocalLiftingRing NumberField
open AutomorphyLiftingStatement hiding Pl
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
open scoped Matrix Classical

noncomputable section
namespace LocalGlobalTorsion
variable {l : ℕ} [Fact l.Prime] {E E' : Cf l} {F : Fld} [NumberField F] [IsCMField F]

/-- Where the places above `l` have residue field `𝔽_l`, a piece for the unramified theorem is one for the split theorem. -/
theorem Pc.IsUnramifiedTwistPiece.ok {D : PGL2HeckeData F E} {c : Pc D E'} {ab : Pl F → kl l} {ρb : Rep 2 (kl l)} {w₀ : Pl F} {X : Finset (Pl F)}
    (h : c.IsUnramifiedTwistPiece ab w₀ X) (hab : AbR D ρb ab) (hF : ∀ w ∈ UnitaryTraceFormula.ovP F l, Nat.card (𝓞 F ⧸ w.asIdeal) = l) :
    c.Ok ρb w₀ X where
  fin := h.fin
  alg := h.alg
  res w hB hc P φ hP hφ := hab w hB hc P φ hP hφ ▸ h.res w hB hc
  dia := h.dia
  val := h.val
  unr := h.unr
  ell w hw h0 h1 := by
    obtain ⟨cyc, -, -, hn, hk⟩ := h.ellU
    obtain ⟨k, hk2, H⟩ := hk w hw h0 h1
    refine ⟨k, hk2, fun n hl => ?_⟩
    have e := hn w hw 1 (by rw [hF w hw, pow_one]) n hl
    rw [pow_one] at e
    rw [H _ (T.GaloisCharacterChoice.v_nat w (T.GaloisCharacterChoice.natCast_notMem_asIdeal_of_not_dvd hw hl)), Units.val_pow_eq_pow_val, ← mul_pow, e, one_pow]

theorem degreeShiftingUniform_of_unramified (h : DegreeShiftingUniformUnramified) : DegreeShiftingUniform := by
  obtain ⟨C, h⟩ := h
  refine ⟨C, fun F _ _ => ?_⟩
  obtain ⟨δ, h⟩ := h F
  refine ⟨δ, fun l _ ι E q N m Y Yu B c ϖ a u Z ρb hF h5 hl hD ha w₀ hw₀ Av E₁ hE hf => ?_⟩
  let ab : Pl F → kl l := fun w => if hw : w ∈ opI Yu B then rs E (a ⟨w, hw⟩) else 0
  have hab : ∀ w : opI Yu B, ab w.1 = rs E (a w) := fun w => dite_eq_left w.2
  obtain ⟨E', X, I, hI, c', h1, h2, h3, h4, h5, h6⟩ := h l ι E q N m Y Yu B c ϖ a u Z ab hF h5 (ModularityOverCMFields.U.SplitPrimesLargeImage.largeUnramifiedSplitPrime_of hl hF) hD
    (fun w => by
      have := ha w
      split_ifs at this ⊢
      exacts [this, (hab w).symm]) w₀ hw₀ Av E₁ hE hf
  refine ⟨E', X, I, hI, c', h1, h2, h3, h4, h5, fun i => ⟨(h6 i).1.ok (fun w hB hc P φ hP hφ => ?_) fun w hw =>
    (ArithmeticGroupCohomology.lrgSplit C l F Fact.out hl w hw).1.2.1, (h6 i).2⟩⟩
  have hY : w ∉ Yu := fun hY => hB (hD.sub.2.1 (hD.sub.1 hY))
  have := ha ⟨w, Or.inl ⟨hB, hc⟩⟩
  rw [ite_eq_right hY] at this
  exact (hab ⟨w, _⟩).trans (this P φ hP hφ)
end LocalGlobalTorsion
