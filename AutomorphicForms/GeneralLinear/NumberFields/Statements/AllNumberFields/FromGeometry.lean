import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.ExactBaseChange
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Parts.TransfersTheorem
import AutomorphicForms.GeneralLinear.NumberFields.RealGroups.InfinitePlaces.ConditionalTheorems
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.ExactLifts
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletedRiemannHypothesis.Main

open NumberField Filter RamanujanSelberg Matrix

noncomputable section
namespace GeneralLinearForms.Link
open LanglandsGroupStatements
namespace Best

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z}
  {ι : QuaternionForms.WeilReal →ₜ* Z.carrier}

def frame4 (hR : A.Real) {Q : AutomorphicGLn.Statement.RationalCuspForms} {F : AutomorphicGLn.Statement.AllForms}
    (hK : AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F) (hQ : FormsAsCovers.Statement.Complete Q)
    (hB : FormsAsCovers.Statement.BaseChange GaussianRationalField) (hC : ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n ℚ, FormsAsCovers.Statement.IsCover f)
    (hG : ∀ n ≥ 1, ∀ f : FormsOfAllRanks.Statement.Eigenform n GaussianRationalField, FormsAsCovers.Statement.IsCover f)
    (hE : LanglandsGroupTheory.Equipped L) (hA : LanglandsGroupTheory.IsAbsolute N) (Λ : ∀ (E : Type) [Field E] [NumberField E], LanglandsGroupTheory.Labels N E)
    {Fr : Nat.Primes → Z.carrier} (hFr : ∀ p, LanglandsGroupTheory.IsFrobenius N p (Fr p)) (hc : FiniteCoverTheory.Completes ι Fr) : Frame4 where
  Z := Z.carrier
  pos := Z.pos
  IsFrobenius := LanglandsGroupTheory.IsFrobenius N
  group := (Λ ℚ).group
  index := (Λ ℚ).index
  IsFrob := (Λ ℚ).IsFrob
  prime := (Λ ℚ).eventually_prime.mono fun _ h θ hθ =>
    let ⟨v, hv, _, hu⟩ := h θ hθ; ⟨v, Maass.Legs.mem_primesAbove.1 hv, hu⟩
  cover := fun n hn f => (hC n hn (toRelease f) L Θ Z N hE hA).2 (Λ ℚ)
  Rep := LanglandsGroupTheory.Represents Θ
  rep := fun _ h => ⟨Z, N, Λ ℚ, h⟩
  rep_tensor := fun _ _ a b => a.tensor b
  Cusp := {π : Q.Form // LanglandsGroupTheory.Represents Θ fun p : Pl ℚ => Q.α π (Weights.Statement.ResidueFieldSize p)}
  α := fun π => Q.α π.1
  forms := fun _ h => by
    obtain ⟨l, hl, e⟩ := FormsAsCovers.Close.exists_rational hE hK h
    refine ⟨l.attach.map fun π => ⟨π.1, hl π.1 π.2⟩, e.mono fun p e => e.trans ?_⟩
    rw [Multiset.bind_map]
    exact (Multiset.attach_bind_coe l fun π => Q.α π (Weights.Statement.ResidueFieldSize p)).symm
  realised := fun π => let ⟨n, hn, f, h⟩ := hR Q F hK hQ hE (Λ GaussianRationalField) π.1 π.2; ⟨n, hn, ofRelease f, h⟩
  ι := ι
  Fr := Fr
  frob := hFr
  pos_ι := hc.pos
  completes := fun π => let ⟨μ, h, ⟨c⟩⟩ := hc.out π; ⟨μ, hasShifts h, ⟨completion c⟩⟩
  RepK := fun _ _ _ => LanglandsGroupTheory.Represents Θ
  rep_rat := fun _ => Iff.rfl
  level := fun E _ _ => level hA (Λ E)
  congrK := fun _ _ _ _ _ a e => a.congr e
  addK := fun _ _ _ _ _ a b => a.add b
  tensorK := fun _ _ _ _ _ a b => a.tensor b
  dualK := fun _ _ _ _ a => a.dual
  induce := fun _ _ _ _ _ a h => a.induce (h.mono fun _ h w hw =>
    let ⟨h0, h1⟩ := h w (Maass.Legs.mem_primesAbove.1 hw); ⟨h0, h1 _ fun _ => Maass.Legs.mem_primesAbove⟩)
  restrict := fun E _ _ _ _ a h => a.restrict (Λ E) (h.mono fun _ h w hw v hv =>
    h w (Maass.Legs.mem_primesAbove.1 hw) v (Maass.Legs.mem_primesAbove.1 hv))
  character := fun _ _ _ χ => hE.character Θ ⟨χ, rfl⟩
  gauss := fun n hn f =>
    let ⟨ρ, h, _⟩ := (hG n hn (toReleaseK f) L Θ Z N hE hA).2 (Λ GaussianRationalField); ⟨Z, N, Λ GaussianRationalField, n, ρ, h.mono fun _ h => h.2⟩
  base := baseChange hB
  repK := fun E _ _ _ d ρ h => ⟨Z, N, Λ E, d, ρ, h⟩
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
  finite := fun E _ _ d ρ => FiniteCoverTheory.Main.no_legs hE hA ⟨Fr, hFr, hc⟩ _ d ρ (Λ E).isOpen
  artin := fun E _ _ d ρ α h f => I.isArtin (FiniteCoverTheory.Main.artin hE hA ⟨Fr, hFr, hc⟩ E (Λ E) d ρ α h f)

end Best

end GeneralLinearForms.Link
