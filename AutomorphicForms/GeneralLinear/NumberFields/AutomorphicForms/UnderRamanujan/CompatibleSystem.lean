import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.UnderRamanujan.ParameterAndWeight
import AutomorphicForms.GeneralLinear.NumberFields.Assembly.Frames.BaseChangeFrame
import AutomorphicForms.GeneralLinear.NumberFields.Parts.Glue
import GaussianModel.FiniteCovers.Assembly.Purity.WeilNumbers
import GaussianModel.FiniteCovers.Assembly.Purity.Companions

open NumberField Filter RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.UnderRamanujan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link

def RationalParameterCorrespondence : Prop := ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
  (∀ γ : Sys ℚ, LanglandsGroupTheory.Represents Θ γ → IsWeaklyAutomorphic γ) ∧ ∀ S (c : Sys ℚ), IsUnimodularCuspidalOff S c → LanglandsGroupTheory.Represents Θ c

section
variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z}
  {ι : QuaternionForms.WeilReal →ₜ* Z.carrier}

def frame4 (C : RationalParameterCorrespondence)
    (hE : LanglandsGroupTheory.Equipped L) (hA : LanglandsGroupTheory.IsAbsolute N) (Λ : ∀ (E : Type) [Field E] [NumberField E], LanglandsGroupTheory.Labels N E)
    {Fr : Nat.Primes → Z.carrier} (hFr : ∀ p, LanglandsGroupTheory.IsFrobenius N p (Fr p)) (hc : FiniteCoverTheory.Completes ι Fr) : Frame4 where
  Z := Z.carrier
  IsFrobenius := LanglandsGroupTheory.IsFrobenius N
  prime := (Λ ℚ).eventually_prime.mono fun _ h θ hθ =>
    let ⟨v, hv, _, hu⟩ := h θ hθ; ⟨v, Maass.Legs.mem_primesAbove.1 hv, hu⟩
  ι := ι
  Fr := Fr
  frob := hFr
  completes := fun π => let ⟨μ, h, ⟨c⟩⟩ := hc.out π; ⟨μ, hasShifts h, ⟨completion c⟩⟩
  RepK := fun _ _ _ => LanglandsGroupTheory.Represents Θ
  repQ := fun γ => ⟨(C L Θ hE).1 γ, fun h => by
    obtain ⟨S, r, c, hc, e⟩ := h.fam
    have : LanglandsGroupTheory.Represents Θ (∑ i, c i) := Finset.sum_induction c _ (fun _ _ a b => a.add b) ⟨Z, N, Λ ℚ, 0, 1, .of_forall fun v u _ => by simp⟩
      fun i _ => (C L Θ hE).2 S _ (hc i)
    exact this.congr ((ev_notMem S).mono fun v hv => by rw [e v hv, Finset.sum_apply])⟩
  level := fun E _ _ => level hA (Λ E)
  congrK := fun _ _ _ _ _ a e => a.congr e
  tensorK := fun _ _ _ _ _ a b => a.tensor b
  dualK := fun _ _ _ _ a => a.dual
  induce := fun _ _ _ _ _ a h => a.induce (h.mono fun _ h w hw =>
    let ⟨h0, h1⟩ := h w (Maass.Legs.mem_primesAbove.1 hw); ⟨h0, h1 _ fun _ => Maass.Legs.mem_primesAbove⟩)
  restrict := fun E _ _ _ _ a h => a.restrict (Λ E) (h.mono fun _ h w hw v hv =>
    h w (Maass.Legs.mem_primesAbove.1 hw) v (Maass.Legs.mem_primesAbove.1 hv))
  character := fun _ _ _ χ => hE.character Θ ⟨χ, rfl⟩
  tg := inferInstance
  dense := fun _ _ _ _ _ γ _ => LanglandsGroupTheory.mem_of_frobenius N γ
  sub := fun E _ _ => (Λ E).group
  indexK := fun E _ _ => (Λ E).index
  Frob := fun E _ _ => (Λ E).IsFrob
  exK := fun E _ _ => (Λ E).eventually_exists
  repIff := fun E _ _ _ => ⟨fun h => (h.absolute hA).2 (Λ E), fun h => ⟨Z, N, Λ E, h⟩⟩
  conj_mem := fun E _ _ => FiniteCoverTheory.Join.conj_mem (Λ E).isOpen (ι.comp FiniteCoverTheory.toWeil)
  induced := fun E _ _ d ρ α h => by
    obtain ⟨e, he, h1, h2⟩ := FiniteCoverTheory.Forms.exists_induced (LanglandsGroupTheory.Forms.isSpectrum_iff.2 ⟨d, ρ, rfl⟩) h
    obtain ⟨m, σ, rfl⟩ := LanglandsGroupTheory.Forms.isSpectrum_iff.1 he
    refine ⟨m, σ, h1, h2.mono fun p h θ hθ T hT x => ?_⟩
    rw [show T = Maass.Legs.primesAbove E p from Finset.ext fun v => (hT v).trans Maass.Legs.mem_primesAbove.symm]
    exact h θ hθ x
end

end GeneralLinearForms.UnderRamanujan
