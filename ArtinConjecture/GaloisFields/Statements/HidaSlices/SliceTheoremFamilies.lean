import ArtinConjecture.GaloisFields.Statements.ZetaTower.LevelTowers
import ArtinConjecture.GaloisFields.Families.SliceRings.Statements
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra
open ArtinGalois.Fam (Datum Coef Loci FamilyThroughAnchor F0 Axis FiniteOrderDiamondBase Slice Seed IsLimField CanP Lies PadicComplexUltrapower)
open DworkFamily.St (Fld Gal AbsGaloisRat)
open scoped Classical
noncomputable section
namespace ArtinGalois.ZW
variable [CanP] {J : ArtinGalois.Fam.Base} {D : Datum J} {c : Coef J} {A : F0 D} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
  {𝓕 : FamilyThroughAnchor 𝔊 φ0} {a : Axis A 𝓕} {b : FiniteOrderDiamondBase D c}

structure Fits (Bz : ArtinSoluble.Z.Base J.p) : Prop where
  ι : ∀ x : PadicAlgCl J.p, Bz.ι (J.iC x) = x
  E : Bz.E.toSubgroup = J.E.fixingSubgroup

variable (D A) in
structure Reached where
  L : LimitField J.p
  m : ℕ
  F : ℕ → ℕ → Fld
  e : ℕ → ℕ
  inst : ∀ n, NumberField (F m n)
  lim : IsLimField J.p (F m)
  seq : IsFieldSeq L.toSubgroup fun n => Gal (F m n)
  chain : ∀ᶠ n in NatHyperfilter, F 0 n = D.K ∧ (∀ i < m, ArtinGalois.Data.CycExt (e i) (F i n) (F (i + 1) n)) ∧ ¬ A.TildeCompositumField ≤ F m n

def RootsPow {R : Type} [CommRing R] (f : ℕ) (P Q : Polynomial R) : Prop :=
  ∀ (k : Type) [Field k] (j : R →+* k) (r : Multiset k), P.map j = ofRoots r → Q.map j = ofRoots (r.map (· ^ f))

def IsOf (π : Form) {K : DworkFamily.St.Fld} [NumberField K] {n : ℕ} (φ : RamanujanSelberg.G K n → ℂ) : Prop :=
  ∃ pos cusp odd sph k inf, π = ⟨K, ⟨n, pos, φ, cusp⟩, 0, odd, sph, k, inf⟩

structure IsBase {Bz : ArtinSoluble.Z.Base J.p} (Sl : Slice a b) (X : Family Bz (LimitField.ofField J.p D.K) Sl.Λ) : Prop where
  rank : X.N = J.p
  level : X.S₀ = FamilyThroughAnchor.SR D
  pts : ∀ x, x ∈ X.pts ↔ Sl.IsFiniteOrderSlicePoint x ∧ 𝓕.ClW (x.comp Sl.s)
  forms : ∀ x ∈ X.pts, ∃ χ y Fs, 𝓕.Appr χ y Fs ∧ 𝓕.Ext y (x.comp Sl.s) ∧ ∀ᶠ n in NatHyperfilter, IsOf (X.π x n) (Fs n)
  H : ∀ v w, Place.ofSeq J.p v ∉ X.S₀ → (∀ n, Lies (v n).ideal (w n)) →
    X.H (Place.ofSeq J.p v) = (𝓕.FamilyHeckePolynomial w).map (Sl.s.comp 𝓕.toW)

def Invol (R : Reached D A) (g : 𝔾 J.p) : Prop :=
  toAbsoluteGalois J.p g ∈ Gal D.F ∧ toAbsoluteGalois J.p g ∉ Gal J.E ∧ g * g ∈ FamilyThroughAnchor.GaloisSubgroupOfK D ∧ (∀ h ∈ FamilyThroughAnchor.GaloisSubgroupOfK D, g * h * g⁻¹ ∈ FamilyThroughAnchor.GaloisSubgroupOfK D) ∧
    (∀ h ∈ R.L, g * h * g⁻¹ ∈ R.L) ∧ g * g ∈ R.L

def InvolK (D : Datum J) (g : 𝔾 J.p) : Prop :=
  toAbsoluteGalois J.p g ∈ Gal D.F ∧ toAbsoluteGalois J.p g ∉ Gal J.E ∧ g * g ∈ FamilyThroughAnchor.GaloisSubgroupOfK D ∧ ∀ h ∈ FamilyThroughAnchor.GaloisSubgroupOfK D, g * h * g⁻¹ ∈ FamilyThroughAnchor.GaloisSubgroupOfK D

structure SliceFamilyTower (Bz : ArtinSoluble.Z.Base J.p) (Sl : Slice a b) where
  X0 : Family Bz (LimitField.ofField J.p D.K) Sl.Λ
  base : IsBase Sl X0
  fam : ∀ R : Reached D A, Family Bz R.L Sl.Λ
  rank : ∀ R, (fam R).N = J.p
  level : ∀ R, (fam R).S₀ = FamilyThroughAnchor.SR D
  bc : ∀ R, ∃ d ∈ nonZeroDivisors Sl.Λ, ∀ x ∈ X0.pts, x d ≠ 0 →
    x ∈ (fam R).pts ∧ ∀ᶠ m in NatHyperfilter, (X0.π x m).IsBC ((fam R).π x m)
  roots : ∀ R, ∀ w ∉ FamilyThroughAnchor.SR D, RootsPow (w.resDeg R.L / w.resDeg (FamilyThroughAnchor.GaloisSubgroupOfK D)) (X0.H w) ((fam R).H w)
  polarised0 : ∀ g, InvolK D g → X0.Polarised g
  polarised : ∀ R g, Invol R g → (fam R).Polarised g

def SliceFamilyTower.HasMeas {Bz : ArtinSoluble.Z.Base J.p} {Sl : Slice a b} (T : SliceFamilyTower Bz Sl) : Prop :=
  T.X0.HasMeasures ∧ ∀ R, (T.fam R).HasMeasures

def AllSl (P : ∀ (J : ArtinGalois.Fam.Base) (D : Datum J) (c : Coef J) (A : F0 D) (𝔊 : Loci D c) (φ0 : RamanujanSelberg.G D.K D.N → ℂ)
    (𝓕 : FamilyThroughAnchor 𝔊 φ0) (a : Axis A 𝓕) (b : FiniteOrderDiamondBase D c), Slice a b → ArtinSoluble.Z.Base J.p → Prop) : Prop :=
  ∀ J D c A 𝔊 φ0 𝓕 a b Sl Bz, Seed A c φ0 → D.N = J.p → Fits Bz → P J D c A 𝔊 φ0 𝓕 a b Sl Bz

section nodes
open Polynomial

def ReachK : Prop := AllSl fun J D _ A _ _ _ _ _ _ _ => ∃ R : Reached D A, R.m = 0 ∧ R.L = LimitField.ofField J.p D.K

def FiniteOrderPointsDense₂ : Prop := AllSl fun _ _ _ _ _ _ 𝓕 _ _ Sl _ =>
  ∀ h : Sl.Λ, (∀ x, Sl.IsFiniteOrderSlicePoint x → 𝓕.ClW (x.comp Sl.s) → x h = 0) → h = 0
def FiniteOrderDenseAll : Prop := ArtinGalois.Fam.SliceBasicProperties → ArtinGalois.Fam.SliceCompleteLocal → FiniteOrderPointsDense₂

def FiniteOrderPointsCountable : Prop := AllSl fun _ _ _ _ _ _ _ _ _ Sl _ => {x | Sl.IsFiniteOrderSlicePoint x}.Countable
def FiniteOrderCountableAll : Prop := ArtinGalois.Fam.SliceCompleteLocal → FiniteOrderPointsCountable

def PowPolyN : Prop := ∀ f d : ℕ, 0 < f → ∃ Φ : ℕ → MvPolynomial (Fin (d + 1)) ℤ, ∀ (R : Type) [CommRing R] (P : R[X]),
  P.natDegree ≤ d → RootsPow f P
    (∑ i ∈ Finset.range (d * f + 1), C (MvPolynomial.eval₂ (Int.castRingHom R) (fun k : Fin (d + 1) => P.coeff k) (Φ i)) * X ^ i)

structure IsBaseChangeFamily {Bz : ArtinSoluble.Z.Base J.p} {Sl : Slice a b} (X : Family Bz (LimitField.ofField J.p D.K) Sl.Λ) (R : Reached D A)
    (Y : Family Bz R.L Sl.Λ) : Prop where
  d : ∃ d ∈ nonZeroDivisors Sl.Λ, ∀ x, x ∈ Y.pts ↔ x ∈ X.pts ∧ x d ≠ 0
  bc : ∀ x ∈ Y.pts, ∀ᶠ m in NatHyperfilter, (X.π x m).IsBC (Y.π x m)
  rank : Y.N = J.p
  level : Y.S₀ = FamilyThroughAnchor.SR D
  roots : ∀ w ∉ FamilyThroughAnchor.SR D, RootsPow (w.resDeg R.L / w.resDeg (FamilyThroughAnchor.GaloisSubgroupOfK D)) (X.H w) (Y.H w)

end nodes
end ArtinGalois.ZW
