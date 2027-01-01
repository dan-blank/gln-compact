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
def X3 (i : ℕ) : Submodule ℂ M.u.M.Y :=
  (Submodule.pi Set.univ fun _ => M.Zs).comap M.u.i ⊓
    (⨅ (p : Finset (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) × ArtinGalois.ArchimedeanStandardDatum.δN M.l) (_ : p.1.card ≠ i), LinearMap.ker ((LinearMap.proj p).comp M.u.i)) ⊓
    ⨅ k : (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).K, LinearMap.ker (M.u.M.π k.1 - ((AutomorphicCohomology.pulledBackGeneralLinearLevel M.L).χ k : ℂ) • LinearMap.id)
end sp
abbrev Frm' {B : Base} {D : Datum B} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
  {S : Set (RamanujanSelberg.Pl D.K)} {A : RamanujanSelberg.Pl D.K → Multiset ℂ} (M : CohomologyModelData D Uw S A) : Type :=
  AutomorphicCohomology.Frm (ArtinGalois.ArchimedeanStandardDatum.GiN D.K M.n) (AutomorphicCohomology.GfN D.K M.n) (ArtinGalois.ArchimedeanStandardDatum.ιN D.K M.n) (ArtinGalois.ArchimedeanStandardDatum.δN M.l)
end ArtinGalois.HarmonicCochainModel
