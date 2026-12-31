import ArtinConjecture.GaloisFields.Statements.LocalKernels.BoundedLocalFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGalois.AutomorphicHeckeAnalysis.L8

section loc
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
def IsMirabolicInvariantSplit {G : Glob F k} (Q : QS G) (m r' : ℕ) (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K))
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) : Prop :=
  ∀ (a₁ a₂ p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
    (∀ j, p₁.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
    (∀ j, p₂.val (Fin.last r') j = if j = Fin.last r' then 1 else 0) →
    Q.SplitSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p₁) (a₂ * p₂) = Q.SplitSliceIntegral (m + 1) (r' + 1) Φ a₁ a₂
def SplitLevelCompatible {G : Glob F k} (Q : QS G) (m r' : ℕ) (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K))
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : SplitWhittakerFamily Q m Φ) : Prop :=
  ∀ o (g₁ g₂ : Q.x.G (m + 1)) (p₁ p₂ : Q.x.G (r' + 1)), p₁.val ∈ V → p₂.val ∈ V →
    (∀ i, p₁.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
    (∀ i, p₂.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
    (∀ h₁ h₂ : Q.x.G (m + 1), h₁.val = upperLeftBlockEmbed (m + 1) p₁.val → h₂.val = upperLeftBlockEmbed (m + 1) p₂.val →
      E.W₁ o (g₁ * h₁) = E.W₁ o g₁ ∧ E.W₂ o (g₂ * h₂) = E.W₂ o g₂ ∧
      ∀ s, Φ (upperLeftBlockEmbed (m + 1) p₁.val⁻¹ * s * upperLeftBlockEmbed (m + 1) p₂.val) = Φ s)
def IsMirabolicInvariantInert {G : Glob F k} (Q : QL G) (m r' : ℕ) (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K))
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) : Prop :=
  ∀ (a₁ p : Q.x.G (r' + 1)), p.val ∈ V → (∀ i, p.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) →
    Q.InertSliceIntegral (m + 1) (r' + 1) Φ (a₁ * p) = Q.InertSliceIntegral (m + 1) (r' + 1) Φ a₁
def InertLevelCompatible {G : Glob F k} (Q : QL G) (m r' : ℕ) (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K))
    (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (E : ArtinGalois.EllipticWhittakerLocal.Fam Q m Φ) : Prop :=
  ∀ o (g₀ p : Q.x.G (m + 1)), (∃ p' : Q.x.G (r' + 1), p'.val ∈ V ∧
      (∀ i, p'.val (Fin.last r') i = if i = Fin.last r' then 1 else 0) ∧ p.val = Q.ul (m + 1) p'.val) →
    E.W o (g₀ * p) = E.W o g₀ ∧ ∀ s, Φ (Q.act s p.val) = Φ s
def sliceK {G : Glob F k} (Q : QS G) (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (t : ℤ)
    (K2 : Q.x.G r → Q.x.G r → ℂ) (s : ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₁ : Q.x.G r => ∫ b₁ : QL.Tri r → Q.x.K, LocalCorrespondence.iwasawaIntegral₂ Q.D fun a₂ : Q.x.G r => ∫ b₂ : QL.Tri r → Q.x.K,
    LocalCorrespondence.ev (fun c₁ : Q.x.G r => LocalCorrespondence.ev (fun c₂ : Q.x.G r =>
      if ‖c₁.val.det‖ * ‖c₂.val.det‖ = (Q.x.q : ℝ) ^ t then
        Q.SplitSliceIntegral n r Φ c₁ c₂ * K2 c₁ c₂ * ((‖c₁.val.det‖ * ‖c₂.val.det‖ : ℝ) : ℂ) ^ s else 0) (Q.uT b₂ * a₂.val))
      (Q.uT b₁ * a₁.val) ∂Measure.pi fun _ => Q.D.dx ∂Measure.pi fun _ => Q.D.dx
end loc

def LanglandsDatumLocalComponents : Prop := (∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr) ∧
  ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (v : (places k).V) (r' : ℕ) (St : RamanujanSelberg.RealIsobaricSum k)
    (Sg : Finset (RamanujanSelberg.Pl k)) (x : ArtinGalois.Pair.Dat k), IsDatumOfIsobaricSum Sg (r' + 1) St x →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
    (∀ h : (places k).split v, ∃ (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (r' + 1))
      (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf (conjOf (g.Qs v h).w)) (r' + 1)) (ω₁ ω₂ : (g.Qs v h).x.Kˣ →* ℂˣ),
      IsobaricHasFiniteParameter rr (g.Qs v h).w St (rr (g.Qs v h).x (r' + 1) σ₁) ∧
      IsobaricHasFiniteParameter rr (conjOf (g.Qs v h).w) St (rr _ (r' + 1) σb) ∧ IsConjugateTransport₂ σb σ₂ ∧
      σ₁.Generic ∧ σb.Generic ∧ σ₂.Generic ∧ HasExponentsBelowHalf σ₁ ∧ HasExponentsBelowHalf σ₂ ∧ σ₁.IsCentralCharacter ω₁ ∧ σ₂.IsCentralCharacter ω₂) ∧
    (∀ h : ¬ (places k).split v, ∃ (lam : ℂ) (σ' : LocalCorrespondence.Irr (g.Qi v h).x (r' + 1)) (ωP : (g.Qi v h).x.Kˣ →* ℂˣ),
      (g.Qi v h).Lam ε lam ∧ lam ≠ 0 ∧ IsobaricHasFiniteParameter rr (g.Qi v h).w St (rr (g.Qi v h).x (r' + 1) σ') ∧
      σ'.Generic ∧ HasExponentsBelowHalf σ' ∧ σ'.IsCentralCharacter ωP)

def WhittakerConjTransport : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (w w' : RamanujanSelberg.Pl k) (r : ℕ) (σb : LocalCorrespondence.Irr (LocalCorrespondence.lf w') r)
  (σ₂ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r), IsConjugateTransport₂ σb σ₂ → ∀ e : (LocalCorrespondence.lf w').K ≃+* (LocalCorrespondence.lf w).K, Continuous e →
  (∀ a : k, e (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)) →
  ∀ (χ : AddChar (LocalCorrespondence.lf w').K Circle) (W : (LocalCorrespondence.lf w').G r → ℂ), W ∈ σb.Wh χ →
    (fun c => W (Matrix.GeneralLinearGroup.map e.symm.toRingHom c)) ∈ σ₂.Wh (χ.compAddMonoidHom e.symm.toAddMonoidHom)

def AddCharLocalComponents : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (r : ℕ) (v : (places k).V),
  (∀ h : (places k).split v, (g.Qs v h).w ≠ conjOf (g.Qs v h).w ∧ (g.Z r).ψl (g.Qs v h).w = (g.Qs v h).D.ψ ∧
    ∀ e : (LocalCorrespondence.lf (conjOf (g.Qs v h).w)).K ≃+* (g.Qs v h).x.K, Continuous e →
    (∀ a : k, e (algebraMap k _ a) = algebraMap k _ (IsCMField.complexConj k a)) →
    ((g.Z r).ψl (conjOf (g.Qs v h).w)).compAddMonoidHom e.symm.toAddMonoidHom = (g.Qs v h).D.ψ⁻¹) ∧
  (∀ h : ¬ (places k).split v, (g.Z r).ψl (g.Qi v h).w = (g.Qi v h).Dx.ψ)

def LiftM : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (Sg : Finset (RamanujanSelberg.Pl k)) (m : ℕ) (π : Fin m → Form k)
  (F : (Fin m → ℝ) → ℂ), Continuous F → Measurable (lift Sg π F)
end ArtinGalois.AutomorphicHeckeAnalysis.LocalAveragingPieces
