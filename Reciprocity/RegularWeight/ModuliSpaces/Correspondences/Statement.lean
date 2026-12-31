import Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
import Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GeometricData02
import Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.ReductionSystems
import Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HodgeBundleHasseInvariant
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
variable [Rank]
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob KEq)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG
structure Cx : Type 1 where
  k : Type
  [fk : Field k]
  [nk : NumberField k]
  D : Dat k
  i : Lev D
  L : SplitPlaceIdempotents D.O D.I
  O₀ : Type
  [cr : CommRing O₀]
  [dom : IsDomain O₀]
  [dvr : IsDiscreteValuationRing O₀]
  [cz : CharZero O₀]
  s₀ : 𝓞 k →+* O₀
  inj : Function.Injective s₀
  ok : i.Ok s₀
  ov : OvL L s₀
  hn : ¬ L.l ∣ i.n
  ht : ¬ L.l ∣ i.t
  hm : ¬ L.l ∣ i.m
  S : Sh i s₀
  dm : ℕ
  [sm : SmoothOfRelativeDimension dm S.f]
  Xb : SmallScheme₄
  fb : Xb ⟶ Sp O₀
  proj : EtaleCohomologyTheory.IsProj fb
  j : S.X ⟶ Xb
  [op : IsOpenImmersion j]
  jf : j ≫ fb = S.f
attribute [instance] Cx.fk Cx.nk Cx.cr Cx.dom Cx.dvr Cx.cz Cx.sm Cx.op
section
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {T : Type} [CommRing T]
abbrev toAbelianSchemeWithAction (u : NaiveModuliObject i T) : AbelianSchemeWithAction D.O T D.g := ⟨u.X, u.ι⟩
def Lvl (m : ℕ) (u u' : NaiveModuliObject i T) (φ : Hom u.X u'.X) : Prop :=
  (∀ j, Hom.app φ _ (show u.X.Pt (𝟙 _) from u.u.P j) = m • (show u'.X.Pt (𝟙 _) from u'.u.P j)) ∧
    ∀ s, Hom.app φ _ (u.Q s) = m • u'.Q s
def TyL (L : SplitPlaceIdempotents D.O D.I) (w : D.I) (j : ℕ) (u u' : NaiveModuliObject i T) (φ : Hom u.X u'.X) : Prop :=
  L.IsIsogenyOfHeckeType w j (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') (pcl u) (pcl u') φ ∧ Lvl L.l u u' φ
end
namespace Cx
variable (c : Cx)
def IsObjectAtPoint {T : Type} [CommRing T] (s : c.O₀ →+* T) (x : Sp T ⟶ c.S.X) (u : NaiveModuliObject c.i T) : Prop := x ≫ c.S.c = c.S.pt s u
def IsPointOfTowerPoint {Ω : Type} [Field Ω] (s : c.O₀ →+* Ω) (p : InfiniteLevelPoint c.D (s.comp c.s₀)) (x : Sp Ω ⟶ c.S.X) : Prop :=
  ∃ u, IsImageAtLevel c.i p u ∧ c.IsObjectAtPoint s x u
end Cx
def IsLevelImageBy {k : Type} [Field k] [NumberField k] {D : Dat k} (i : Lev D) {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} (p : InfiniteLevelPoint D s)
    (u : NaiveModuliObject i Ω) (θ : Hom p.X u.X) : Prop :=
  IsIso (Hom.m θ) ∧ IsOrderLinearHom p.i u.ι θ ∧ LocallyIsomorphicOnBase p.X (pb (Hom.m θ) u.u.pol) (tp p.L i.t) ∧
    (∀ j, (p.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ (u.u.P j).1) ∧
    ∀ r, (p.μ.η (i.x r)).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ (u.Q r).1
def IsAttachedIsogeny {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D} {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} (m : ℕ) (δ : D.G)
    (p p' : InfiniteLevelPoint D s) (u u' : NaiveModuliObject i Ω) (φ : Hom u.X u'.X) : Prop :=
  ∃ (θ : Hom p.X u.X) (θ' : Hom p'.X u'.X), IsLevelImageBy i p u θ ∧ IsLevelImageBy i p' u' θ' ∧
    ∀ y, Hom.app φ _ (Hom.app θ _ (p.μ.η (δ • y))) = Hom.app θ' _ (p'.μ.η (m • y))
structure HeckeCorrespondenceScheme (c : Cx) (w : c.D.I) (j : ℕ) : Type 1 where
  C : SmallScheme₄
  c₁ : C ⟶ c.S.X
  c₂ : C ⟶ c.S.X
  ov : c₁ ≫ c.S.f = c₂ ≫ c.S.f
  fin : IsFinite (pullback.lift c₁ c₂ ov)
  flat : Flat (c₂ ≫ c.S.f)
  red : IsReduced C
  Rep : ∀ {T : Type} [CommRing T] (_ : c.O₀ →+* T) (_ : Sp T ⟶ C) (u u' : NaiveModuliObject c.i T), Hom u.X u'.X → Prop
  at₂ : ∀ {T : Type} [CommRing T] {s : c.O₀ →+* T} {z u u' φ}, Rep s z u u' φ → c.IsObjectAtPoint s (z ≫ c₂) u
  at₁ : ∀ {T : Type} [CommRing T] {s : c.O₀ →+* T} {z u u' φ}, Rep s z u u' φ → c.IsObjectAtPoint s (z ≫ c₁) u'
  ex : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (s : c.O₀ →+* T) z u u', c.IsObjectAtPoint s (z ≫ c₂) u → c.IsObjectAtPoint s (z ≫ c₁) u' →
    ∃ φ, Rep s z u u' φ
  eq_iff : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] {s : c.O₀ →+* T} {z z' u u' φ φ'}, Rep s z u u' φ →
    Rep s z' u u' φ' → (z = z' ↔ φ = φ')
  bc : ∀ {T T' : Type} [CommRing T] [IsNoetherianRing T] [CommRing T'] [IsNoetherianRing T'] {s : c.O₀ →+* T} (σ : T →+* T')
    {z u u' φ} (v v' : NaiveModuliObject c.i T') (φ' : Hom v.X v'.X) (g : v.X.A ⟶ u.X.A) (g' : v'.X.A ⟶ u'.X.A), Rep s z u u' φ →
    IsBaseChangeUpToLocallyTrivial σ u v g → IsBaseChangeUpToLocallyTrivial σ u' v' g' → Hom.m φ' ≫ g' = g ≫ Hom.m φ → Rep (σ.comp s) (spm σ ≫ z) v v' φ'
  atPlace₃ : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] {s : c.O₀ →+* T} {z u u' φ}, Rep s z u u' φ →
    c.L.AtW w 1 (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') (pcl u) (pcl u') φ ∧ Lvl c.L.l u u' φ ∧
      c.L.DividesAtPlace (c.L.c w) (X := toAbelianSchemeWithAction u) (Y₁ := toAbelianSchemeWithAction u) (Y₂ := toAbelianSchemeWithAction u') (c.L.mul (toAbelianSchemeWithAction u) 1) φ
  typ : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] {s : c.O₀ →+* T} {z u u' φ}, Rep s z u u' φ →
    TyL c.L w j u u' φ
  gen : ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω) (x x' : Sp Ω ⟶ c.S.X) u u' φ,
    Function.Injective s → c.IsObjectAtPoint s x u → c.IsObjectAtPoint s x' u' → TyL c.L w j u u' φ → ∃ z, Rep s z u u' φ
def ObjAt : Prop := ∀ c : Cx,
  (∀ (T : Type) [CommRing T] (s : c.O₀ →+* T) (x : Sp T ⟶ c.S.X), x ≫ c.S.f = spm s → ∃ u, c.IsObjectAtPoint s x u) ∧
  (∀ (T : Type) [CommRing T] (s : c.O₀ →+* T) x u, c.IsObjectAtPoint s x u → x ≫ c.S.f = spm s) ∧
  (∀ (T T' : Type) [CommRing T] [CommRing T'] (s : c.O₀ →+* T) (σ : T →+* T') x u v, c.IsObjectAtPoint s x u →
    (c.IsObjectAtPoint (σ.comp s) (spm σ ≫ x) v ↔ ∃ g, IsBaseChangeUpToLocallyTrivial σ u v g)) ∧
  (∀ (T : Type) [CommRing T] [IsNoetherianRing T] (s : c.O₀ →+* T) x u, c.IsObjectAtPoint s x u →
    KottwitzCondition c.D (s.comp c.s₀) u.X u.ι ∧ KEq u.X u.u.pol c.i.t ∧ IsPol (toAbelianSchemeWithAction u) (pcl u) c.i.t) ∧
  (∀ (T : Type) [CommRing T] [IsNoetherianRing T] (s : c.O₀ →+* T) x x' u u' (θ : Hom u.X u'.X) (m : ℕ), c.IsObjectAtPoint s x u →
    c.IsObjectAtPoint s x' u' → IsIso (Hom.m θ) → IsOrderLinearHom u.ι u'.ι θ → Mult (pcl u) (pcl u') θ 1 →
    Lvl (c.L.l ^ m) u u' (c.L.l ^ m • θ) → x = x' ∧ IsBaseChangeUpToLocallyTrivial (RingHom.id T) u' u (Hom.m θ)) ∧
  (∀ (T : Type) [CommRing T] (u v : NaiveModuliObject c.i T) (s : c.O₀ →+* T) (g : v.X.A ⟶ u.X.A), IsBaseChangeUpToLocallyTrivial (RingHom.id T) u v g →
    ∃ θ : Hom v.X u.X, Hom.m θ = g ∧ IsIso g ∧ IsOrderLinearHom v.ι u.ι θ ∧ Mult (pcl v) (pcl u) θ 1 ∧ Lvl 1 v u θ) ∧
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (s : c.O₀ →+* κ) [IsLocalHom s] x u, c.IsObjectAtPoint s x u → c.L.HasHeightAndDimension (toAbelianSchemeWithAction u)
def IsogMult : Prop := ∀ (O : Type) [CommRing O] [StarRing O] (T : Type) [CommRing T] [IsNoetherianRing T] (g : ℕ)
  (X Y : AbelianSchemeWithAction O T g) (c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A) (c' : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A) (t m : ℕ) (φ : Hom X.X Y.X), 0 < t → 0 < m →
  IsPol X c t → Mult c c' φ m → ∃ ψ : Hom Y.X X.X, Hom.comp ψ φ = (t * m) • Hom.id X.X
def HensExt : Prop := ∀ (T : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T],
  ∃ (T' : Type) (_ : CommRing T') (_ : IsDomain T') (_ : IsDiscreteValuationRing T') (_ : HenselianLocalRing T')
    (φ : T →+* T'), IsLocalHom φ ∧ Function.Injective φ
def IsogenyLatticeDictionary : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (i : Lev D) (L : SplitPlaceIdempotents D.O D.I) (w : D.I)
  (E : Type) [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E) (lw : PELLocalDataAtPlace D L w v) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  (s : 𝓞 k →+* Ω) (j : ℕ), ¬ L.l ∣ i.n → ¬ L.l ∣ i.t → ¬ L.l ∣ i.m → IsUnit (s D.dis) → 1 ≤ j → j ≤ 2 * Rank.r →
  (∀ a : LocalGL₃ v, lw.inc a ∈ i.K ↔ a ∈ KLf v) ∧
  (∀ a ∈ i.K, ∃ b ∈ KLf v, ∀ δ, Commute (a * (lw.inc b)⁻¹) (lw.inc δ)) ∧
  (∀ (p p' : InfiniteLevelPoint D s) (u u' : NaiveModuliObject i Ω), ∀ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j, Rel (lw.inc δ) p p' → IsImageAtLevel i p u → IsImageAtLevel i p' u' →
    ∃ φ, IsAttachedIsogeny L.l (lw.inc δ) p p' u u' φ) ∧
  (∀ (p p' : InfiniteLevelPoint D s) (u u' : NaiveModuliObject i Ω) φ, ∀ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j, Rel (lw.inc δ) p p' → IsAttachedIsogeny L.l (lw.inc δ) p p' u u' φ →
    TyL L w j u u' φ) ∧
  (∀ (p : InfiniteLevelPoint D s) (u u' : NaiveModuliObject i Ω) φ, IsImageAtLevel i p u → u'.Adm s → TyL L w j u u' φ →
    ∃ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j, ∃ p', Rel (lw.inc δ) p p' ∧ IsAttachedIsogeny L.l (lw.inc δ) p p' u u' φ) ∧
  ∀ (p p' q q' : InfiniteLevelPoint D s) (u u' : NaiveModuliObject i Ω) φ φ' (δ δ' : D.G), Rel δ p p' → Rel δ' q q' → IsAttachedIsogeny L.l δ p p' u u' φ →
    IsAttachedIsogeny L.l δ' q q' u u' φ' → (φ = φ' ↔ ∃ a ∈ i.K, Rel a p q ∧ δ⁻¹ * a * δ' ∈ i.K)
def HeckeCorrespondenceExists : Prop := ∀ (c : Cx) (w : c.D.I) (j : ℕ), j ≤ 2 * Rank.r → Nonempty (HeckeCorrespondenceScheme c w j)
def HeckeCorrLegsProper : Prop := ∀ (c : Cx) (w : c.D.I) (j : ℕ) (J : HeckeCorrespondenceScheme c w j), IsProper J.c₁ ∧ IsProper J.c₂
def HeckeCorrLegsFiniteEtale : Prop := ∀ (c : Cx) (w : c.D.I) (j : ℕ) (J : HeckeCorrespondenceScheme c w j) (E : Type) [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E)
  (_ : PELLocalDataAtPlace c.D c.L w v) (K : Type) [Field K] [CharZero K] (s : c.O₀ →+* K) (Xe Ce : SmallScheme₄) (g : Xe ⟶ c.S.X) (fe : Xe ⟶ Sp K)
  (gC : Ce ⟶ J.C) (d : Ce ⟶ Xe), 1 ≤ j → j ≤ 2 * Rank.r → Function.Injective s → IsPullback g fe c.S.f (spm s) →
  (IsPullback gC d J.c₂ g ∨ IsPullback gC d J.c₁ g) → IsFinite d ∧ Etale d
def HeckeCorrTopLegsIso : Prop := ∀ (c : Cx) (w : c.D.I) (J : HeckeCorrespondenceScheme c w (2 * Rank.r)) (E : Type) [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E)
  (_ : PELLocalDataAtPlace c.D c.L w v), IsIso J.c₁ ∧ IsIso J.c₂
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
variable [Rank]
open _root_.MiddleDegreeVanishing (SmoothAmbientOverTrait GenericallyEtaleCorrespondence)
open _root_.MiddleDegreeVanishing.HeckeCorrespondence (RationalPointOver LocEq)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob KEq)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG
structure Cy : Type 1 extends Cx where
  Ω : Type
  [fΩ : Field Ω]
  [ac : IsAlgClosed Ω]
  [czΩ : CharZero Ω]
  𝒪 : ValuationSubring Ω
  [tr : EtaleCohomologyTheory.Trait 𝒪 Ω]
  r : O₀ →+* 𝒪
  [loc : IsLocalHom r]
  rinj : Function.Injective r
  alg : ∀ x : Ω, IsAlgebraic (𝒪.subtype.comp r).range x
  algQ : Algebra.IsAlgebraic ℚ Ω
  nf : ValuedInNumberField r
  lws : ∀ w, ∃ (E : Type) (_ : Field E) (_ : NumberField E) (v : AutomorphyLiftingStatement.Pl E), Nonempty (PELLocalDataAtPlace D L w v)
  A : SmoothAmbientOverTrait 𝒪 Ω dm
  a : A.X ⟶ S.X
  sq : IsPullback a A.f S.f (spm r)
attribute [instance] Cy.fΩ Cy.ac Cy.czΩ Cy.tr Cy.loc
namespace Cy
variable (c : Cy)
abbrev κ : Type := ResidueField c.𝒪
abbrev sκ : c.O₀ →+* c.κ := (residue c.𝒪).comp c.r
abbrev sΩ : c.O₀ →+* c.Ω := c.𝒪.subtype.comp c.r
abbrev sT (T : Type) [CommRing T] [Algebra c.κ T] : c.O₀ →+* T := (algebraMap c.κ T).comp c.sκ
abbrev ia : c.A.Xs ⟶ c.S.X := c.A.i ≫ c.a
def AtK (x : c.A.Pts) (u : NaiveModuliObject c.i c.κ) : Prop := c.toCx.IsObjectAtPoint c.sκ (x.1 ≫ c.ia) u
def Has (Q : AbelianSchemeWithAction c.D.O c.κ c.D.g → Prop) : Set (RationalPointOver c.A.fs) := {x | ∃ u, c.AtK x u ∧ Q (toAbelianSchemeWithAction u)}
def NonOrdinaryStratum (w : c.D.I) : Set (RationalPointOver c.A.fs) := c.Has fun X => ¬ c.L.IsOrdinaryAtPlace₂ w X
def PS (w : c.D.I) : Set (RationalPointOver c.A.fs) := c.Has fun X => c.L.SSp w X
def clo (P : Set (RationalPointOver c.A.fs)) : Set c.A.Xs := closure (RationalPointOver.pt '' P)
end Cy
def OrdSymC : Prop := ∀ (c : Cy) (w : c.D.I) (x : c.A.Pts) (u : NaiveModuliObject c.i c.κ), c.AtK x u →
  (c.L.IsOrdinaryAtPlace₂ w (toAbelianSchemeWithAction u) ↔ c.L.IsOrdinaryAtPlace₂ (c.L.c w) (toAbelianSchemeWithAction u))
def PtClosed {κ : Type} [Field κ] {X : SmallScheme₄} {f : X ⟶ Sp κ} (P : Set (RationalPointOver f)) : Prop :=
  ∀ y : RationalPointOver f, y ∉ P → ∃ U : X.Opens, y.pt ∈ U ∧ ∀ x : RationalPointOver f, x.pt ∈ U → x ∉ P
def StrEq : Prop := ∀ (c : Cy) (w : c.D.I), PtClosed (c.NonOrdinaryStratum w) ∧ True ∧ True ∧ True
abbrev FTy (c : Cx) (w : c.D.I) {T : Type} [CommRing T] (u u' : NaiveModuliObject c.i T) (φ : Hom u.X u'.X) : Prop :=
  c.L.IsFrobeniusType w (X := toAbelianSchemeWithAction u) (Y := toAbelianSchemeWithAction u') (pcl u) (pcl u') φ
def IsBaseChangeHeckeCorr {c : Cy} {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme c.toCx w j) (T : GenericallyEtaleCorrespondence c.A) : Prop :=
  ∃ b : T.C ⟶ J.C, IsPullback b T.c₂ J.c₂ c.a ∧ T.c₁ ≫ c.a = b ≫ J.c₁
def HeckeCorrIntegralPoints : Prop := ∀ (c : Cy) (w : c.D.I) (j : ℕ) (J : HeckeCorrespondenceScheme c.toCx w j) (E : Type) [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E)
  (_ : PELLocalDataAtPlace c.D c.L w v), 1 ≤ j → j ≤ 2 * Rank.r → (∃ T : GenericallyEtaleCorrespondence c.A, IsBaseChangeHeckeCorr J T) ∧
  (∀ T : GenericallyEtaleCorrespondence c.A, IsBaseChangeHeckeCorr J T → (∀ x' x : c.A.Pts, T.Rel x' x ↔
      ∃ z : Sp c.κ ⟶ J.C, z ≫ J.c₁ = x'.1 ≫ c.ia ∧ z ≫ J.c₂ = x.1 ≫ c.ia) ∧
    ∀ y : c.A.Lifts, ∃ e : {z : Sp c.𝒪 ⟶ T.C // z ≫ T.c₂ = y.1} ≃
        {z : Sp c.Ω ⟶ J.C // z ≫ J.c₂ = spm c.𝒪.subtype ≫ y.1 ≫ c.a},
      ∀ z (y' : c.A.Lifts), z.1 ≫ T.c₁ = y'.1 ↔ (e z).1 ≫ J.c₁ = spm c.𝒪.subtype ≫ y'.1 ≫ c.a) ∧
  (∀ z : Sp c.κ ⟶ J.C, z ≫ J.c₂ ≫ c.S.f = spm c.sκ →
    ∃ y : Sp c.𝒪 ⟶ J.C, y ≫ J.c₂ ≫ c.S.f = spm c.r ∧ spm (residue c.𝒪) ≫ y = z) ∧
  ∀ (z : Sp c.Ω ⟶ J.C) (y : Sp c.𝒪 ⟶ c.S.X), y ≫ c.S.f = spm c.r →
    (z ≫ J.c₂ = spm c.𝒪.subtype ≫ y → ∃! z' : Sp c.𝒪 ⟶ J.C, spm c.𝒪.subtype ≫ z' = z ∧ z' ≫ J.c₂ = y) ∧
    (z ≫ J.c₁ = spm c.𝒪.subtype ≫ y → ∃! z' : Sp c.𝒪 ⟶ J.C, spm c.𝒪.subtype ≫ z' = z ∧ z' ≫ J.c₁ = y)
def IsPt {c : Cx} {w : c.D.I} {j : ℕ} (J : HeckeCorrespondenceScheme c w j) {Ω : Type} [Field Ω] (s : c.O₀ →+* Ω) (δ : c.D.G) (z : Sp Ω ⟶ J.C)
    (p p' : InfiniteLevelPoint c.D (s.comp c.s₀)) : Prop :=
  Rel δ p p' ∧ ∃ u u' φ, IsAttachedIsogeny c.L.l δ p p' u u' φ ∧ J.Rep s z u u' φ
def HeckeCorrGeometricPoints : Prop := ∀ (c : Cx) (w : c.D.I) (j : ℕ) (J : HeckeCorrespondenceScheme c w j) (E : Type) [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E)
  (lw : PELLocalDataAtPlace c.D c.L w v) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : c.O₀ →+* Ω), 1 ≤ j → j ≤ 2 * Rank.r →
  Function.Injective s → ∀ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j,
  (∀ p p', Rel (lw.inc δ) p p' → ∃! z, IsPt J s (lw.inc δ) z p p') ∧
  (∀ z p p', IsPt J s (lw.inc δ) z p p' → c.IsPointOfTowerPoint s p (z ≫ J.c₂) ∧ c.IsPointOfTowerPoint s p' (z ≫ J.c₁)) ∧
  (∀ z : Sp Ω ⟶ J.C, z ≫ J.c₂ ≫ c.S.f = spm s → ∃ p p', IsPt J s (lw.inc δ) z p p') ∧
  (∀ (z : Sp Ω ⟶ J.C) p, c.IsPointOfTowerPoint s p (z ≫ J.c₂) → ∃ δ' ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j, ∃ p', IsPt J s (lw.inc δ') z p p') ∧
  ∀ δ' ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j, ∀ z z' p p' q q', IsPt J s (lw.inc δ) z p p' → IsPt J s (lw.inc δ') z' q q' →
    (z = z' ↔ ∃ a ∈ c.i.K, Rel a p q ∧ (lw.inc δ)⁻¹ * a * lw.inc δ' ∈ c.i.K)
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
open scoped Matrix
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
variable [Rank]
open _root_.MiddleDegreeVanishing (GenericallyEtaleCorrespondence IsFrobeniusOnProjectiveLine Reach)
open _root_.MiddleDegreeVanishing.HeckeCorrespondence (RationalPointOver)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob KEq)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG
variable {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
structure GoodReductionTowerPoints (c : Cy) (w : c.D.I) (lw : PELLocalDataAtPlace c.D c.L w v) where
  P : Type 1
  act : P → LocalGL₃ v → P
  act_one : ∀ p, act p 1 = p
  act_mul : ∀ p a b, act p (a * b) = act (act p a) b
  tpt : P → InfiniteLevelPoint c.D (c.sΩ.comp c.s₀)
  rel : ∀ p δ, Rel (lw.inc δ) (tpt p) (tpt (act p δ))
  pt : P → c.A.Lifts
  gen : ∀ p, c.toCx.IsPointOfTowerPoint c.sΩ (tpt p) (spm c.𝒪.subtype ≫ (pt p).1 ≫ c.a)
  surj : ∀ (y : c.A.Lifts) q, c.toCx.IsPointOfTowerPoint c.sΩ q (spm c.𝒪.subtype ≫ y.1 ≫ c.a) → ∃ p, tpt p = q ∧ pt p = y
  u : P → NaiveModuliObject c.i c.κ
  holds_at_field : ∀ p, c.AtK (pt p).red (u p)
  pol : ∀ p, IsPol (toAbelianSchemeWithAction (u p)) (pcl (u p)) c.i.t
  rk : ∀ p, c.L.HasHeightAndDimension (toAbelianSchemeWithAction (u p))
  sp : ∀ p, c.D.V →+ (u p).X.P c.κ
  sp₁ : ∀ p, IsPrimaryPointsMarking c.L w (toAbelianSchemeWithAction (u p)) ((sp p).comp lw.ι₁)
  sp₂ : ∀ p, IsPrimaryPointsMarking c.L (c.L.c w) (toAbelianSchemeWithAction (u p)) ((sp p).comp lw.ι₂)
  isog : ∀ p δ r, HasBoundedDenominators c.L.l r δ → ∃ φ, IsRed c.L w r δ (X := toAbelianSchemeWithAction (u p)) (Y := toAbelianSchemeWithAction (u (act p δ))) (pcl _) (pcl _)
    ((sp p).comp lw.ι₁) ((sp p).comp lw.ι₂) ((sp (act p δ)).comp lw.ι₁) ((sp (act p δ)).comp lw.ι₂) φ ∧
    Lvl (c.L.l ^ r) (u p) (u (act p δ)) φ
  redJ : ∀ j (J : HeckeCorrespondenceScheme c.toCx w j) p, 1 ≤ j → j ≤ 2 * Rank.r → ∀ δ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j, ∀ (z : Sp c.𝒪 ⟶ J.C) φ,
    IsPt J c.sΩ (lw.inc δ) (spm c.𝒪.subtype ≫ z) (tpt p) (tpt (act p δ)) →
    J.Rep c.sκ (spm (residue c.𝒪) ≫ z) (u p) (u (act p δ)) φ →
    IsRed c.L w 1 δ (X := toAbelianSchemeWithAction (u p)) (Y := toAbelianSchemeWithAction (u (act p δ))) (pcl _) (pcl _)
      ((sp p).comp lw.ι₁) ((sp p).comp lw.ι₂) ((sp (act p δ)).comp lw.ι₁) ((sp (act p δ)).comp lw.ι₂) φ
def GoodReductionTowerPoints.sys {c : Cy} {w : c.D.I} {lw : PELLocalDataAtPlace c.D c.L w v} (R : GoodReductionTowerPoints c w lw) : ReductionSystem c.κ c.D.g c.L w v c.i.t where
  P := R.P
  act := R.act
  act_one := R.act_one
  act_mul := R.act_mul
  ob p := toAbelianSchemeWithAction (R.u p)
  c p := pcl (R.u p)
  pol := R.pol
  rk := R.rk
  s₁ p := (R.sp p).comp lw.ι₁
  s₂ p := (R.sp p).comp lw.ι₂
  sp₁ := R.sp₁
  sp₂ := R.sp₂
  isog p δ r h := (R.isog p δ r h).imp fun _ h => h.1
def ReductionSystemExists : Prop := ∀ (c : Cy) (w : c.D.I) (E : Type) [Field E] [NumberField E] (v : AutomorphyLiftingStatement.Pl E) (lw : PELLocalDataAtPlace c.D c.L w v),
  Nonempty (GoodReductionTowerPoints c w lw)
structure GD₀ (c : Cy) (w : c.D.I) (v : AutomorphyLiftingStatement.Pl E) where
  lw : PELLocalDataAtPlace c.D c.L w v
  J : ∀ j, 1 ≤ j → j ≤ 2 * Rank.r → HeckeCorrespondenceScheme c.toCx w j
  T : ℕ → GenericallyEtaleCorrespondence c.A
  hT : ∀ j h₁ h₂, IsBaseChangeHeckeCorr (J j h₁ h₂) (T j)
  R : GoodReductionTowerPoints c w lw
def StrMem : Prop := ∀ (c : Cy) (w : c.D.I),
  (∀ x : c.A.Pts, ∃ u, c.AtK x u) ∧ True ∧ True ∧
  ∀ (x : c.A.Pts) u, c.AtK x u → IsPol (toAbelianSchemeWithAction u) (pcl u) c.i.t ∧ c.L.HasHeightAndDimension (toAbelianSchemeWithAction u) ∧
    (x.pt ∈ c.clo (c.NonOrdinaryStratum w) ↔ ¬ c.L.IsOrdinaryAtPlace₂ w (toAbelianSchemeWithAction u)) ∧ True ∧
    True ∧ (c.L.IsOrdinaryAtPlace₂ w (toAbelianSchemeWithAction u) ↔ c.L.IsOrdinaryAtPlace₂ (c.L.c w) (toAbelianSchemeWithAction u))
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG
def IsogenyAtPlaceIffClosedConditions : Prop := ∀ (O : Type) [CommRing O] [StarRing O] [IsDomain O] [Module.Free ℤ O] [Module.Finite ℤ O] (W : Type)
  [Fintype W] (L : SplitPlaceIdempotents O W) (g : ℕ) (T : Type) [CommRing T] [IsNoetherianRing T] (w : W) (t : ℕ) (X Y : AbelianSchemeWithAction O T g)
  (c : _root_.UnitaryShimuraModels.Cl.Pic X.X.A) (c' : _root_.UnitaryShimuraModels.Cl.Pic Y.X.A) (φ : Hom X.X Y.X), ¬ L.l ∣ t → IsPol X c t → IsPol Y c' t →
  (∀ ψ : Hom Y.X X.X, IsOrderLinearHom X.i Y.i φ → Mult c c' φ (L.l ^ 2) → Hom.comp ψ φ = L.l ^ 2 • Hom.id X.X →
    Kills (L.l • Hom.id X.X) (Hom.comp φ (End.h (X.i (1 - L.e w)))) →
    L.AtW w 1 c c' φ ∧ L.DividesAtPlace (L.c w) (Y₁ := X) (Y₂ := Y) (L.mul X 1) φ ∧ L.DividesAtPlace w (Y₁ := Y) (Y₂ := X) φ (L.mul X 1)) ∧
  ∀ j, L.IsIsogenyOfHeckeType w j c c' φ → Kills (L.l • Hom.id X.X) (Hom.comp φ (End.h (X.i (1 - L.e w))))
def QuasiInverseIsLocal : Prop := ∀ (T : Type) [CommRing T] [IsNoetherianRing T] (g : ℕ) (X Y : AbS T g) (φ : Hom X Y) (ψ₀ : Hom Y X)
  (n m : ℕ), 0 < n → Hom.comp ψ₀ φ = n • Hom.id X →
  (∀ x : T, x ≠ 0 → ∃ (A : Type) (_ : CommRing A) (σ : T →+* A) (X' Y' : AbS A g) (a : X'.A ⟶ X.A) (b : Y'.A ⟶ Y.A)
    (φ' : Hom X' Y') (ψ' : Hom Y' X'), σ x ≠ 0 ∧ IsBC σ X X' a ∧ IsBC σ Y Y' b ∧ Hom.m φ' ≫ b = a ≫ Hom.m φ ∧
    Hom.comp ψ' φ' = m • Hom.id X') → ∃ ψ : Hom Y X, Hom.comp ψ φ = m • Hom.id X
end IwahoriModel.IsogenyCorrespondence
end
end
