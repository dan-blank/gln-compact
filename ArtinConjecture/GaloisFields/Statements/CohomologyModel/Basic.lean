import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.DeRhamHypotheses
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
instance auxComplex {B : Base} (D : Datum B) : IsTotallyComplex D.K :=
  letI := (IntermediateField.inclusion D.hEK).toRingHom.toAlgebra
  isTotallyComplex_of_algebra B.E D.K
def cG {N n : ℕ} (h : N = n + 1) (R : Type) [CommRing R] : GL (Fin N) R →* GL (Fin (n + 1)) R :=
  Units.map (Matrix.reindexAlgEquiv R R (finCongr h)).toMonoidHom
def thA {B : Base} (D : Datum B) (S0 : Finset (RamanujanSelberg.Pl D.K)) (m : ℕ) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) :
    AutomorphicCohomology.TS S0 m →ₐ[ℂ] ℂ :=
  MvPolynomial.aeval fun p => ev D p.1.1 (p.2.val + 1) (A p.1.1)
def generalisedEigenspaceOfSystem {ι T M : Type} [CommRing T] [AddCommGroup M] [Module T M] (x : ι → T) : Submodule T M :=
  ⨅ p, ⨆ k : ℕ, Submodule.torsionBy T M (x p ^ k)
structure CohomologyModelData {B : Base} (D : Datum B) (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)))
    (S : Set (RamanujanSelberg.Pl D.K)) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) : Type 1 where
  n : ℕ
  hN : D.N = n + 1
  S0 : Finset (RamanujanSelberg.Pl D.K)
  hS0 : (S0 : Set (RamanujanSelberg.Pl D.K)) = S
  [groupStructure₂ : SimpleTraceFormula.LG (ArtinGalois.ArchimedeanStandardDatum.GiN D.K n)]
  [lgf : SimpleTraceFormula.LG (AutomorphicCohomology.GfN D.K n)]
  l : ArtinGalois.RCt.WeightWithModels D.K (n + 1)
  uni : l.Uni
  u : ArtinGalois.ArchimedeanStandardDatum.GeneralLinearDatum₂ l
  L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa D.K (n + 1))
  hL : L = ArithmeticGroupCohomology.Level.triv ℂ (ArithmeticGroupCohomology.prodGL fun w => (Uw w).map (cG hN (w.adicCompletion D.K)))
  hLev : ArtinGalois.RCt.IsLevelOutsideGL L S0
  a : L.Act (AutomorphicCohomology.TS S0 (n + 1))
  sph : AutomorphicCohomology.IsSph a
  a' : (AutomorphicCohomology.pulledBackGeneralLinearLevel L).Act (AutomorphicCohomology.TS S0 (n + 1))
  ha' : ∀ t g, (a'.op t).coeff g = (a.op t).coeff (AutomorphicCohomology.eN D.K n g) *
    ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((1, AutomorphicCohomology.eN D.K n g) : AutomorphicRepresentationsGL.GA D.K (Fin (n + 1)))) ^ (-l.ex / 2) : ℝ) : ℂ)
  Wl : ArithmeticGroupCohomology.GLq D.K (n + 1) →* Matrix l.δ l.δ ℂ
  hWl : ∀ γ, Wl γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)
  Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin (n + 1))
  hPi : Pi.Wt l.a
  eig : ArtinGalois.RCt.LocEig a (thA D S0 (n + 1) A) Pi
  Zs : Submodule ℂ u.d.g.π.E
  cor : u.d.cor Zs (Pi.twAbs (l.ex / 2))
attribute [instance] CohomologyModelData.groupStructure₂ CohomologyModelData.lgf
section sp
variable {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A)
abbrev CohomologyModelData.T : Type := AutomorphicCohomology.TS M.S0 (M.n + 1)
def CohomologyModelData.x (p : {v // v ∉ M.S0} × Fin (M.n + 1)) : M.T :=
  MvPolynomial.X p - MvPolynomial.C (thA D M.S0 (M.n + 1) A (MvPolynomial.X p))
abbrev CohomologyModelData.cfW : Rep M.T (ArithmeticGroupCohomology.GLq D.K (M.n + 1)) := AutomorphicCohomology.coefficientModule M.a (AutomorphicCohomology.matRep M.Wl) (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K (M.n + 1))
abbrev CohomologyModelData.cfG : Rep M.T M.u.Γ :=
  AutomorphicCohomology.coefficientModule M.a' (AutomorphicCohomology.matRep (M.u.w.W.comp ((MonoidHom.fst _ _).comp M.u.Γ.subtype))) ((MonoidHom.snd _ _).comp M.u.Γ.subtype)
def X1 (i : ℕ) : Submodule M.T (AutomorphicCohomology.coefficientCohomology M.a (AutomorphicCohomology.matRep M.Wl) (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K (M.n + 1)) i) := generalisedEigenspaceOfSystem M.x
def X2 (i : ℕ) : Submodule M.T (AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i) := generalisedEigenspaceOfSystem M.x
def X3 (i : ℕ) : Submodule ℂ M.u.M.Y :=
  (Submodule.pi Set.univ fun _ => M.Zs).comap M.u.i ⊓
    (⨅ (p : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l) (_ : p.1.card ≠ i), LinearMap.ker ((LinearMap.proj p).comp M.u.i)) ⊓
    ⨅ k : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K, LinearMap.ker (M.u.M.π k.1 - ((AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).χ k : ℂ) • LinearMap.id)
def hkR (w : RamanujanSelberg.Pl D.K) (tw : GL (Fin D.N) (w.adicCompletion D.K)) : MonoidAlgebra ℂ (ArithmeticGroupCohomology.GLa D.K (M.n + 1)) :=
  ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicGL w) ((Uw w).map (cG M.hN _)) (cG M.hN _ tw)
def hkG (w : RamanujanSelberg.Pl D.K) (tw : GL (Fin D.N) (w.adicCompletion D.K)) : MonoidAlgebra ℂ (AutomorphicCohomology.GfN D.K M.n) :=
  ArithmeticGroupCohomology.dbl ℂ ((UnitaryTraceFormula.e0 D.K (M.n + 1)).toMulEquiv.symm.toMonoidHom.comp (ArithmeticGroupCohomology.localToAdelicGL w)) ((Uw w).map (cG M.hN _)) (cG M.hN _ tw)
def IsLocalHeckeOperatorOnCoefficients (w : RamanujanSelberg.Pl D.K) (tw : GL (Fin D.N) (w.adicCompletion D.K)) (ψ : M.cfW ⟶ M.cfW) : Prop :=
  ∀ (f : M.cfW) g, (show ArithmeticGroupCohomology.Fn M.a (M.l.δ → ℂ) from ψ.hom f).1 g =
    ArithmeticGroupCohomology.transl _ (hkR M w tw) (show ArithmeticGroupCohomology.Fn M.a (M.l.δ → ℂ) from f).1 g
def IsLocalHeckeOperatorOnFunctions (w : RamanujanSelberg.Pl D.K) (tw : GL (Fin D.N) (w.adicCompletion D.K)) (ψ : M.cfG ⟶ M.cfG) : Prop :=
  ∀ (f : M.cfG) g, (show ArithmeticGroupCohomology.Fn M.a' (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ) from ψ.hom f).1 g =
    ArithmeticGroupCohomology.transl _ (hkG M w tw) (show ArithmeticGroupCohomology.Fn M.a' (ArtinGalois.ArchimedeanStandardDatum.δN M.l → ℂ) from f).1 g
def opW (ψ : M.cfW ⟶ M.cfW) (i : ℕ) := ((groupCohomology.functor M.T (ArithmeticGroupCohomology.GLq D.K (M.n + 1)) i).map ψ).hom
def opG (ψ : M.cfG ⟶ M.cfG) (i : ℕ) := ((groupCohomology.functor M.T M.u.Γ i).map ψ).hom
end sp
abbrev Frm' {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A) : Type :=
  AutomorphicCohomology.Frm (ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (AutomorphicCohomology.GfN D.K M.n) (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) (ArtinGalois.ArchimedeanStandardDatum.δN M.l)
def C4 : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) Uw S A (M : CohomologyModelData D Uw S A) (i : ℕ),
  ∃ infl : AutomorphicCohomology.coefficientCohomology M.a (AutomorphicCohomology.matRep M.Wl) (ArithmeticGroupCohomology.rationalToAdelicGL₅ D.K (M.n + 1)) i →ₗ[M.T] AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i,
    Set.InjOn infl (X1 M i) ∧ (∀ x ∈ X1 M i, infl x ∈ X2 M i) ∧
    ((i = 0 ∨ X1 M (i - 1) = ⊥) → ∀ y ∈ X2 M i, ∃ x ∈ X1 M i, infl x = y) ∧
    ∀ w ∈ S, ∀ tw ψ, IsLocalHeckeOperatorOnCoefficients M w tw ψ → ∃ ψ', IsLocalHeckeOperatorOnFunctions M w tw ψ' ∧ ∀ x ∈ X1 M i, infl (opW M ψ i x) = opG M ψ' i (infl x)
def C2a : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) Uw S A (M : CohomologyModelData D Uw S A) (i : ℕ),
  ∃ (cl : Frm' M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i) (hr : M.u.M.Y →ₗ[ℂ] Frm' M),
    AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl ∧ AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr ∧
    (∀ y ∈ X3 M i, ∀ y' ∈ X3 M i, ∀ s : ℂ, cl (hr (s • y + y')) = algebraMap ℂ M.T s • cl (hr y) + cl (hr y')) ∧
    Set.InjOn (fun y => cl (hr y)) (X3 M i) ∧ (∀ y ∈ X3 M i, cl (hr y) ∈ X2 M i) ∧
    ∀ w ∈ S, ∀ tw ψ', IsLocalHeckeOperatorOnFunctions M w tw ψ' → ∀ y ∈ X3 M i,
      cl (hr (M.u.M.π.asAlgebraHom (hkG M w tw) y)) = opG M ψ' i (cl (hr y))
def C2b : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) Uw S A (M : CohomologyModelData D Uw S A) (i : ℕ) (cl : Frm' M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i)
  (hr : M.u.M.Y →ₗ[ℂ] Frm' M), AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl → AutomorphicCohomology.HarmonicRepresentatives M.u.w M.u.d.g M.u.i hr →
  ∀ x ∈ X2 M i, ∃ y ∈ X3 M i, cl (hr y) = x
end ArtinGalois.HarmonicCochainModel
