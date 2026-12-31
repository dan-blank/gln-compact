import Mathlib
import AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.Statements
import AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.WittVectorsComplete
noncomputable section
open Classical
namespace PadicSections.G.TiltIntegersPerfect
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.LocalFieldIntegersDefinitions

theorem valuationSubring_charP₂ {l : ℕ} {B : Type} [Field B] [CharP B l] (O : ValuationSubring B) : CharP O l := by
  refine ⟨fun n => ?_⟩
  rw [← CharP.cast_eq_zero_iff B l n]
  constructor
  · intro h; have := congrArg (fun x : O => (x : B)) h; simpa using this
  · intro h; apply Subtype.ext; simpa using h

theorem valuationSubring_perfectRing {l : ℕ} [hl : Fact l.Prime] {B : Type} [Field B] [CharP B l] {C : Type} [NormedField C]
    (O : ValuationSubring B) [CharP O l] (sh : B →*₀ C) (hmem : ∀ a, a ∈ O ↔ ‖sh a‖ ≤ 1)
    (hperf : Function.Bijective fun a : B => a ^ l) : PerfectRing O l := by
  refine PerfectRing.ofSurjective O l ?_
  intro a
  obtain ⟨b, hb⟩ := hperf.2 (a : B)
  have hb' : b ^ l = (a : B) := hb
  have hbO : b ∈ O := by
    rw [hmem]
    have ha := (hmem a).1 a.2
    rw [← hb', map_pow, norm_pow] at ha
    by_contra hc
    push Not at hc
    have : 1 < ‖sh b‖ ^ l := one_lt_pow₀ hc hl.out.ne_zero
    linarith
  refine ⟨⟨b, hbO⟩, ?_⟩
  apply Subtype.ext
  show (b ^ l : B) = a
  exact hb'

end PadicSections.G.TiltIntegersPerfect
