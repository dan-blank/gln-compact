import Mathlib
import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra
import ArtinConjecture.GaloisFields.Statements.AutomorphicForms.Defs
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

def PlaceLiesAbove {A B : Fld} (w : RamanujanSelberg.Pl B) (v : RamanujanSelberg.Pl A) : Prop :=
  ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 B) = w.asIdeal ∧ P.under (𝓞 A) = v.asIdeal
def rs {A B : Fld} (h : A ≤ B) {R : Type} [CommRing R] (σ : B →+* R) : A →+* R :=
  σ.comp (IntermediateField.inclusion h).toRingHom
def Ind {A : Fld} {p : ℕ} [Fact p.Prime] (σ : A →+* Ql p) (v : RamanujanSelberg.Pl A) : Prop :=
  ∀ x : 𝓞 A, x ∈ v.asIdeal ↔ ‖σ x‖ < 1

structure Base where
  b : ℕ
  p : ℕ
  [fp : Fact p.Prime]
  hp : p = 2 * b + 1
  h7 : 7 ≤ p
  κ : ℕ
  hκ : 2 ≤ κ
  iC : Ql p ≃+* ℂ
  jp : Qb →+* Ql p
  E : Fld
  [nE : NumberField E]
  [tcE : IsTotallyComplex E]
  dE : Module.finrank ℚ E = 2
  spl : ∃ v v' : RamanujanSelberg.Pl E, v ≠ v' ∧ (p : 𝓞 E) ∈ v.asIdeal ∧ (p : 𝓞 E) ∈ v'.asIdeal
attribute [instance] Base.fp Base.nE Base.tcE

structure Datum (B : Base) where
  F : Fld
  K : Fld
  [nF : NumberField F]
  [nK : NumberField K]
  [trF : IsTotallyReal F]
  hEK : B.E ≤ K
  hFK : F ≤ K
  hEF : B.E ⊓ F = ⊥
  kk : Fld
  hkk : kk ≤ B.E ⊔ F
  vv : RamanujanSelberg.Pl kk
  hvv : (B.p : 𝓞 kk) ∈ vv.asIdeal
  usesPlaceSet : Bool
  S0 : Finset (RamanujanSelberg.Pl F)
  hS0 : ∀ v : RamanujanSelberg.Pl F, (B.p : 𝓞 F) ∈ v.asIdeal → v ∈ S0
  nn : Ideal (𝓞 F)
  hnn : nn ≠ ⊥
  r : ℕ
  q : Fin r → ℕ → RamanujanSelberg.Pl F
  hq : Function.Injective fun x : Fin r × ℕ => q x.1 x.2
  qS : ∀ i n, q i n ∉ S0
  qt : Fin r → ℕ → RamanujanSelberg.Pl ↥(B.E ⊔ F)
  hqt : ∀ i n, PlaceLiesAbove (qt i n) (q i n)
  q_splitsCompletely : ∀ i n (P : Ideal Zb), P.IsMaximal → P.under (𝓞 F) = (q i n).asIdeal →
    DworkFamily.St.DecompositionGroupAt P ⊓ DworkFamily.St.Gal F ≤ DworkFamily.St.Gal K
  qnorm : ∀ i n, (Ideal.absNorm (q i n).asIdeal : ZMod (B.p ^ n)) = 1
  unif : ∀ i n, (q i n).adicCompletion F
  hunif : ∀ i n, Valued.v (unif i n) = WithZero.exp (-1 : ℤ)
  lg : ∀ i n, (𝓞 F ⧸ (q i n).asIdeal)ˣ →* Multiplicative (ZMod (B.p ^ n))
  hlg : ∀ i n, Function.Surjective (lg i n)
attribute [instance] Datum.nF Datum.nK Datum.trF

namespace Datum
variable {B : Base} (D : Datum B)
instance subfieldInclusion_algebra : Algebra D.F D.K := (IntermediateField.inclusion D.hFK).toRingHom.toAlgebra
abbrev N (_D : Datum B) : ℕ := B.p
def kF : Fld := B.E ⊔ D.F
def P : Set (RamanujanSelberg.Pl D.F) := if D.usesPlaceSet then
  {v | ∃ w : RamanujanSelberg.Pl D.kF, PlaceLiesAbove w v ∧ (∃ e : RamanujanSelberg.Pl B.E, PlaceLiesAbove w e ∧ Ind (B.jp.comp (algebraMap B.E Qb)) e) ∧ PlaceLiesAbove w D.vv} else ∅
def AuxiliaryPlaceSet₂ (n : ℕ) : Set (RamanujanSelberg.Pl D.F) := if n = 0 then ∅ else Set.range fun i => D.q i n
def AbP (w : RamanujanSelberg.Pl D.K) : Prop := ∃ e : RamanujanSelberg.Pl B.E, PlaceLiesAbove w e ∧ Ind (B.jp.comp (algebraMap B.E Qb)) e
def LiesAbovePlaceSet₂ (Z : Set (RamanujanSelberg.Pl D.F)) (w : RamanujanSelberg.Pl D.K) : Prop := ∃ v ∈ Z, PlaceLiesAbove w v
def Above (σ : D.K →+* Ql B.p) (τ : D.F →+* Ql B.p) : Prop :=
  rs D.hFK σ = τ ∧ rs D.hEK σ = B.jp.comp (algebraMap B.E Qb)
def LevelSupportedAwayFromP : Prop := ∀ v : RamanujanSelberg.Pl D.F, D.nn ≤ v.asIdeal → v ∈ D.S0 ∧ v ∉ D.P
end Datum

structure RegularWeightTuple {B : Base} (D : Datum B) where
  l : (D.F →+* Ql B.p) → Fin D.N → ℤ
  mono : ∀ τ, StrictMono (l τ)
def RegularWeightTuple.a {B : Base} {D : Datum B} (lam : RegularWeightTuple D) (τ : D.F →+* Ql B.p) (i : Fin D.N) : ℤ := (B.b : ℤ) - i.val - lam.l τ i
def basic {B : Base} (D : Datum B) : RegularWeightTuple D where
  l τ i := (B.b : ℤ) - i.val - B.κ * ((B.b : ℤ) - i.val)
  mono τ := by
    intro i j h
    have hk := B.hκ
    have : (i.val : ℤ) < j.val := by exact_mod_cast h
    nlinarith
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)
def Oof (B : Base) (Ep : IntermediateField ℚ_[B.p] (Ql B.p)) : Subring (Ql B.p) :=
  Ep.toSubalgebra.toSubring ⊓ ((Valued.v : Valuation (Ql B.p) NNReal).valuationSubring).toSubring
structure Coef (B : Base) where
  Ep : IntermediateField ℚ_[B.p] (Ql B.p)
  fin : FiniteDimensional ℚ_[B.p] Ep
abbrev Coef.O {B : Base} (c : Coef B) : Type := Oof B c.Ep
section rings
variable {B : Base} (D : Datum B) (c : Coef B)
abbrev WeightGroup : Type := (∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ) ⧸
  CommGroup.torsion (∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ)
abbrev Dg : Type := Multiplicative (Fin D.r → ℤ_[B.p])
abbrev DiamondGroupModPow (n : ℕ) : Type := Multiplicative (Fin D.r → ZMod (B.p ^ n))
end rings

section arith
variable {B : Base} {D : Datum B}
abbrev Emb (v : RamanujanSelberg.Pl D.F) : Type := {σ : v.adicCompletion D.F →+* Ql B.p // Continuous σ}
def Emb.res {v : RamanujanSelberg.Pl D.F} (σ : Emb (D := D) v) : D.F →+* Ql B.p := σ.1.comp (algebraMap D.F (v.adicCompletion D.F))
def atv (v : D.P) (x : (v.1.adicCompletionIntegers D.F)ˣ) : ∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ :=
  Pi.mulSingle v x
variable (D) in
structure Arith where
  μ : WeightGroup D →* (Ql B.p)ˣ
  δ : Dg D →* (Ql B.p)ˣ
  cμ : Continuous fun x => (μ x : Ql B.p)
  cδ : Continuous fun x => (δ x : Ql B.p)
  fδ : IsOfFinOrder δ
  χ : ∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ →* (Ql B.p)ˣ
  fχ : ∀ v, IsOfFinOrder (χ v)
  m : (D.F →+* Ql B.p) → ℕ
  m0 : ∀ τ, (∀ v ∈ D.P, ¬ Ind τ v) → m τ = 0
  eq : ∀ (v : D.P) (x : (v.1.adicCompletionIntegers D.F)ˣ),
    (μ (QuotientGroup.mk (atv v x)) : Ql B.p) =
      (χ v x : Ql B.p) * ∏ᶠ σ : Emb (D := D) v.1, σ.1 (x : v.1.adicCompletion D.F) ^ (-(m σ.res : ℤ))
def Arith.Lev (χ : Arith D) (n : ℕ) : Prop :=
  ∀ x : Fin D.r → ℤ_[B.p], χ.δ (Multiplicative.ofAdd ((B.p : ℤ_[B.p]) ^ n • x)) = 1
def Arith.dl (χ : Arith D) (i : Fin D.r) (n : ℕ) (m : ZMod (B.p ^ n)) : Ql B.p :=
  χ.δ (Multiplicative.ofAdd (Pi.single i ((m.val : ℕ) : ℤ_[B.p])))
def lamOf (χ : Arith D) : RegularWeightTuple D where
  l τ i := (basic D).l τ i + if i.val + 1 = D.N then (χ.m τ : ℤ) else 0
  mono τ := by
    intro i j h
    have h1 := (basic D).mono τ h
    have hi : i.val + 1 ≠ D.N := by have := j.2; omega
    simp only [hi, if_false, add_zero]
    split_ifs <;> omega
end arith
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B}

def lastIndex₂ {B : Base} (D : Datum B) : Fin D.N := ⟨D.N - 1, by have := B.h7; unfold Datum.N; omega⟩
def parOf (lam : RegularWeightTuple D) (τ : D.F →+* Ql B.p) : Multiset (ℤ × ℂ) :=
  (Finset.univ : Finset (Fin D.N)).val.map fun i => (2 * lam.a τ i, 0)
def pe (e : D.K →+* ℂ) : D.K →+* Ql B.p := (B.iC.symm : ℂ →+* Ql B.p).comp e
def HasWt (lam : RegularWeightTuple D) (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∀ (w : InfinitePlace D.K) (hw : w.IsComplex) (τ : D.F →+* Ql B.p),
    (D.Above (pe w.embedding) τ → ArtinGalois.Aut.HasComplexLocalParameter w hw φ (parOf lam τ)) ∧
    (D.Above (pe (ComplexEmbedding.conjugate w.embedding)) τ →
      ArtinGalois.Aut.HasComplexLocalParameter w hw φ ((parOf lam τ).map fun x => (-x.1, x.2)))
def ChV (a : LocalCorrespondence.ArtinMapFamily) {w : RamanujanSelberg.Pl D.K} (U : LocalCorrespondence.WD (LocalCorrespondence.lf w) 1) (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ) : Prop :=
  ∀ g : (LocalCorrespondence.lf w).W, a (LocalCorrespondence.lf w) g = x → U.ρ g 0 0 = z
def baseToCompletion (w : RamanujanSelberg.Pl D.K) (x : D.F) : w.adicCompletion D.K :=
  algebraMap D.K (w.adicCompletion D.K) (IntermediateField.inclusion D.hFK x)
def Ucg (w : RamanujanSelberg.Pl D.K) : Set (GL (Fin D.N) (w.adicCompletion D.K)) :=
  {k | (∀ i j, Valued.v (k.val i j) ≤ 1) ∧ (∀ i j, Valued.v (k⁻¹.val i j) ≤ 1) ∧
    ∀ i j, ∃ x ∈ D.nn, Valued.v (k.val i j - if i = j then 1 else 0) ≤ Valued.v (baseToCompletion w (x : D.F))}
def Ord (lam : RegularWeightTuple D) (v : RamanujanSelberg.Pl D.F) (χv : (v.adicCompletionIntegers D.F)ˣ →* (Ql B.p)ˣ) (w : RamanujanSelberg.Pl D.K)
    (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V V', ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → (D.AbP w → V' = V) → (¬ D.AbP w → LocalCorrespondence.WD.IsDual V V') →
    ∃ U : Fin D.N → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, LocalCorrespondence.WD.IsSum U 0 V' ∧
    (∀ i : Fin D.N, i ≠ lastIndex₂ D → (U i).Unr) ∧
    (∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf v) (LocalCorrespondence.lf w), e.Over → ∀ (x : (v.adicCompletionIntegers D.F)ˣ) (u : (LocalCorrespondence.lf w).Kˣ),
      e.nm u = ((x : v.adicCompletionIntegers D.F) : v.adicCompletion D.F) → ChV a (U (lastIndex₂ D)) u (B.iC (χv x))) ∧
    ∀ (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ), (x : (LocalCorrespondence.lf w).K) = (B.p : (LocalCorrespondence.lf w).K) → ChV a (U (lastIndex₂ D)) x z →
      ‖B.iC.symm z‖ = (B.p : ℝ) ^ (∑ᶠ ι : {ι : D.K →+* Ql B.p // Ind ι w}, lam.a (rs D.hFK ι.1) (lastIndex₂ D))
def Blk (χ : Arith D) (i : Fin D.r) (n : ℕ) (w : RamanujanSelberg.Pl D.K) (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ V V', ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → (PlaceLiesAbove w (D.qt i n) → V' = V) →
    (¬ PlaceLiesAbove w (D.qt i n) → LocalCorrespondence.WD.IsDual V V') → ∃ U : Fin D.N → LocalCorrespondence.WD (LocalCorrespondence.lf w) 1, LocalCorrespondence.WD.IsSum U 0 V' ∧
    ∀ e : LocalCorrespondence.Ext (LocalCorrespondence.lf (D.q i n)) (LocalCorrespondence.lf w), e.Over → ∀ j : Fin D.N,
      (j.val < B.b + 1 → (U j).Unr ∧
        ∀ (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ), (x : (LocalCorrespondence.lf w).K) = e.f (D.unif i n) → ChV a (U j) x z → ‖B.iC.symm z - 1‖ < 1) ∧
      (B.b + 1 ≤ j.val →
        (∀ (u : (LocalCorrespondence.lf w).Kˣ) (y : 𝓞 D.F) (t : (𝓞 D.F ⧸ (D.q i n).asIdeal)ˣ), Valued.v (u : (LocalCorrespondence.lf w).K) = 1 →
          (t : 𝓞 D.F ⧸ (D.q i n).asIdeal) = Ideal.Quotient.mk _ y →
          Valued.v (e.nm u - algebraMap D.F ((D.q i n).adicCompletion D.F) (y : D.F)) < 1 →
          ChV a (U j) u (B.iC (χ.dl i n (Multiplicative.toAdd (D.lg i n t))))) ∧
        ∀ (x : (LocalCorrespondence.lf w).Kˣ) (z : ℂ), (x : (LocalCorrespondence.lf w).K) = e.f (D.unif i n) → ChV a (U j) x z → ‖B.iC.symm z + 1‖ < 1)
def IsForm (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  RamanujanSelberg.IsCuspForm φ ∧ χ.Lev n ∧ HasWt (lamOf χ) φ ∧
  (∀ w : RamanujanSelberg.Pl D.K, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w → ArtinGalois.Aut.Unr w φ) ∧
  (∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 ∧ ∀ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ∀ k ∈ Ucg w, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ g) ∧
  (∀ (v : D.P) (w : RamanujanSelberg.Pl D.K), PlaceLiesAbove w v.1 → Ord (lamOf χ) v.1 (χ.χ v) w φ) ∧
  (∀ (i : Fin D.r) (w : RamanujanSelberg.Pl D.K), n ≠ 0 → PlaceLiesAbove w (D.q i n) → Blk χ i n w φ)
def Datum.Neat {B : Base} (D : Datum B) : Prop :=
  ∃ w : RamanujanSelberg.Pl D.K, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w ∧ ∀ k ∈ Ucg w, ∀ m : ℕ, 0 < m → k ^ m = 1 → k = 1

def HasSatakeParameters₂ (w : RamanujanSelberg.Pl D.K) (φ : RamanujanSelberg.G D.K D.N → ℂ) (a : Multiset ℂ) : Prop :=
  ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 ∧ RamanujanSelberg.Sat w ψ a
def GalK {B : Base} (D : Datum B) (g : AbsGaloisRat) : Prop := g ∈ DworkFamily.St.Gal D.F ∧ ∀ x ∈ D.K, g x ∈ D.K
def MapsPlaceTo₅ {B : Base} (D : Datum B) (g : AbsGaloisRat) (w w' : RamanujanSelberg.Pl D.K) : Prop :=
  ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 D.K) = w.asIdeal ∧ (g • P).under (𝓞 D.K) = w'.asIdeal
def IsInv (φ : RamanujanSelberg.G D.K D.N → ℂ) : Prop :=
  ∀ g, GalK D g → ∀ᶠ w in Filter.cofinite, ∀ w' a, MapsPlaceTo₅ D g w w' → HasSatakeParameters₂ w φ a →
    HasSatakeParameters₂ w' φ (if g ∈ DworkFamily.St.Gal B.E then a else a.map (·⁻¹))
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
section hecke
variable {B : Base} (D : Datum B) (c : Coef B)
abbrev PlaceOutsideLevel (n : ℕ) : Type := {w : RamanujanSelberg.Pl D.K // ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w}
abbrev Gen (n : ℕ) : Type := (PlaceOutsideLevel D n × Fin D.N) ⊕ PlaceOutsideLevel D n
variable {D c}
def diamondRepresentativeLift {n : ℕ} (d : DiamondGroupModPow D n) : Dg D := Multiplicative.ofAdd fun i => ((Multiplicative.toAdd d i).val : ℤ_[B.p])
end hecke
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
section cx
open Matrix
variable {B : Base} (D : Datum B) (c : Coef B)
def IsChain {rk : ℕ → ℕ} {R : Type} [CommRing R] (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R)
    (t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) : Prop := ∀ i, d i * t i = t (i + 1) * d i
def ChainHomotopic {rk : ℕ → ℕ} {R : Type} [CommRing R] (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R)
    (t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R) : Prop :=
  ∃ h : ∀ i, Matrix (Fin (rk i)) (Fin (rk (i + 1))) R,
    (t 0 - t' 0 = h 0 * d 0) ∧ ∀ i, t (i + 1) - t' (i + 1) = d i * h i + h (i + 1) * d (i + 1)
variable {D c} {L : Type} [Field L]
variable {H : Type}
def Datum.β {B : Base} (D : Datum B) : ℕ := Fintype.card (InfinitePlace D.K) * (D.N * (D.N - 1) / 2)
end cx
end ArtinGalois.Fam

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
section coh
variable {B : Base} (D : Datum B)
abbrev FiniteAdelicGL₁₁ : Type := GL (Fin D.N) (FiniteAdeleRing (𝓞 D.K) D.K)
def iK : GL (Fin D.N) D.K →* FiniteAdelicGL₁₁ D := Matrix.GeneralLinearGroup.map (algebraMap D.K (FiniteAdeleRing (𝓞 D.K) D.K))
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
def Fu (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) : Submodule R (FiniteAdelicGL₁₁ D → M) where
  carrier := {f | ∀ (u : U) g, f (g * u) = ρ u⁻¹ (f g)}
  add_mem' {f f'} hf hf' u g := by simp only [Pi.add_apply, hf u g, hf' u g, map_add]
  zero_mem' u g := by simp
  smul_mem' r f hf u g := by simp only [Pi.smul_apply, hf u g, map_smul]
def EquivariantFunctionsRep (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) : Representation R (GL (Fin D.N) D.K) (Fu D U ρ) where
  toFun γ :=
    { toFun := fun f => ⟨fun g => f.1 ((iK D γ)⁻¹ * g), fun u g => by
        show f.1 _ = _
        rw [← mul_assoc]; exact f.2 u _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => by simp)
  map_mul' γ γ' := LinearMap.ext fun f => Subtype.ext (funext fun g => by simp [mul_assoc])
abbrev LevelCochainComplex₃ (U : Subgroup (FiniteAdelicGL₁₁ D)) (ρ : Representation R U M) : CochainComplex (ModuleCat R) ℕ :=
  groupCohomology.inhomogeneousCochains (Rep.of (EquivariantFunctionsRep D U ρ))
def LevelInvariantFunctions₂ (U : Subgroup (FiniteAdelicGL₁₁ D)) : Submodule R (FiniteAdelicGL₁₁ D → M) where
  carrier := {f | ∀ u ∈ U, ∀ g, f (g * u) = f g}
  add_mem' {f f'} hf hf' u hu g := by simp only [Pi.add_apply, hf u hu g, hf' u hu g]
  zero_mem' u _ g := rfl
  smul_mem' r f hf u hu g := by simp only [Pi.smul_apply, hf u hu g]
end coh
end ArtinGalois.Fam
