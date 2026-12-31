import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Hypotheses
import Functoriality.SmallRank.Curves.MoretBailly.TotallyRealField
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Functoriality.SmallRank.Curves.MoretBailly.SimpleRoots
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
abbrev FunctionFieldGaloisGroup (F : Fld) : Type := MoretBaillyTheory.ArithmeticGaloisGroup F Qb
abbrev Mat (n : ℕ) (K : Type) : Type := Matrix (Fin n) (Fin n) K
def MemPlaceDecompositionGroup {F : Fld} {a : Qb} (pl : MoretBaillyTheory.PlaceOverPoint₂ a) (h : FunctionFieldGaloisGroup F) : Prop := ∀ z, h.1 z ∈ pl.O ↔ z ∈ pl.O
structure Sg (F : Fld) where
  σ : FunctionFieldGaloisGroup F →* G
  act : ∀ (h : FunctionFieldGaloisGroup F) x, h.1 (kc x) = kc (σ h x)
  mem : ∀ h, σ h ∈ Gal F
  geo : ∀ h : FunctionFieldGaloisGroup F, MoretBaillyTheory.Geo h.1 ↔ σ h = 1
  lift : ∀ (a : Qb) (pl : MoretBaillyTheory.PlaceOverPoint₂ a), ∀ τ ∈ Gal F, τ a = a → ∃ h, MemPlaceDecompositionGroup pl h ∧ σ h = τ
def ConstantActionExists : Prop := ∀ F : Fld, Nonempty (Sg F)
def PlaceImageStatement : Prop := ∀ (g : GK) (σ : Qb ≃+* Qb) (a a' : Qb) (pl : MoretBaillyTheory.PlaceOverPoint₂ a),
  (∀ q : Qb[X], ∃ q' : Qb[X], g (algebraMap Qb[X] Kb q') = algebraMap Qb[X] Kb q ∧ σ (q'.eval a) = q.eval a') →
  ∃ p' : MoretBaillyTheory.PlaceOverPoint₂ a', ∀ z, g z ∈ p'.O ↔ z ∈ pl.O
structure ConjugationTransport (N n u : ℕ) (L : Fld) (c : Qb) (S : Sg (kp L)) where
  γ : Qb
  g : FunctionFieldGaloisGroup (kp L) →* GK
  hγ : γ ^ N = c
  ovr : ∀ h, Over (g h) (S.σ h)
  ht : ∀ h, g h tt = kc (γ / S.σ h γ) * tt
  in0 : ∀ h, S.σ h ∈ Gal L → ScalesParameterByRootOfUnity N n u (g h)
  geo : ∀ h, S.σ h = 1 → Geo (g h)
  geo' : ∀ k, Geo k → ∃ h, S.σ h = 1 ∧ g h = k
  opn : ∀ T : Finset Kb, ∃ T' : Finset Kb, ∀ h : FunctionFieldGaloisGroup (kp L), (∀ z ∈ T', h.1 z = z) → ∀ y ∈ T, g h y = y
  plc : ∀ (a : Qb) (pl : MoretBaillyTheory.PlaceOverPoint₂ a), ∃ p' : MoretBaillyTheory.PlaceOverPoint₂ (a / γ), ∀ h, MemPlaceDecompositionGroup pl h → MoretBaillyTheory.DecOn p' (g h) Set.univ (S.σ h)
def ConjugationTransportExists : Prop := PlaceImageStatement → ∀ (N n u : ℕ) (L : Fld) (c : Qb) (S : Sg (kp L)), Par N n u → K0 N n u ≤ L →
  c ∈ kp L → c ≠ 0 → Nonempty (ConjugationTransport N n u L c S)
def IsCyclotomicCharacterPower (q N : ℕ) [Fact q.Prime] (om : G →* (kl q)ˣ) : Prop := (∀ σ, ∃ b : ZMod q, ActsOnRootsOfUnityByPow q σ b) ∧
  ∀ σ (b : ZMod q), ActsOnRootsOfUnityByPow q σ b → (om σ : kl q) * ((b.val : ℕ) : kl q) ^ (N - 2) = 1
def CyclotomicCharacterPowerExists : Prop := ∀ (q N : ℕ) [Fact q.Prime], ∃ om, IsCyclotomicCharacterPower q N om
structure PolarisedRepWithAdjoint {F : Fld} (S : Sg F) (L : Fld) (n : ℕ) (K : Type) [Field K] where
  ρ : FunctionFieldGaloisGroup F → GL (Fin n) K
  lam : FunctionFieldGaloisGroup F → Kˣ
  J : FunctionFieldGaloisGroup F → GL (Fin n) K
  Ad : FunctionFieldGaloisGroup F →* Equiv.Perm (Mat n K)
  mul : ∀ a b, S.σ a ∈ Gal L → S.σ b ∈ Gal L → ρ (a * b) = ρ a * ρ b
  lmul : ∀ a b, S.σ a ∈ Gal L → S.σ b ∈ Gal L → lam (a * b) = lam a * lam b
  lcj : ∀ s g, S.σ g ∈ Gal L → lam (s * g * s⁻¹) = lam g
  pol : ∀ s g, S.σ s ∉ Gal L → S.σ g ∈ Gal L →
    (ρ (s * g * s⁻¹)).val = (lam g : K) • ((J s).val * (ρ g)⁻¹.valᵀ * (J s)⁻¹.val)
  adi : ∀ h, S.σ h ∈ Gal L → ⇑(Ad h) = C.inn (ρ h).val
  adjoint_eq_outer : ∀ h, S.σ h ∉ Gal L → ⇑(Ad h) = C.out (J h).val
def PolarisedRepConstruction : Prop := ∀ (L : Fld) (S : Sg (kp L)) (n : ℕ) (K : Type) [Field K] (ρ : FunctionFieldGaloisGroup (kp L) → GL (Fin n) K)
  (lam : FunctionFieldGaloisGroup (kp L) → Kˣ) (J : FunctionFieldGaloisGroup (kp L) → GL (Fin n) K), CM (kp L) L →
  (∀ a b, S.σ a ∈ Gal L → S.σ b ∈ Gal L → ρ (a * b) = ρ a * ρ b) →
  (∀ a b, S.σ a ∈ Gal L → S.σ b ∈ Gal L → lam (a * b) = lam a * lam b) →
  (∀ s g, S.σ g ∈ Gal L → lam (s * g * s⁻¹) = lam g) →
  (∀ s g, S.σ s ∉ Gal L → S.σ g ∈ Gal L →
    (ρ (s * g * s⁻¹)).val = (lam g : K) • ((J s).val * (ρ g)⁻¹.valᵀ * (J s)⁻¹.val)) →
  (∀ M : Mat n K, (∀ g, S.σ g ∈ Gal L → M * (ρ g).val = (ρ g).val * M) → ∃ a : K, M = a • 1) →
  ∃ A : PolarisedRepWithAdjoint S L n K, A.ρ = ρ ∧ A.lam = lam ∧ A.J = J
section
variable {L : Fld} {S : Sg (kp L)} {n : ℕ}
def Spc {q : ℕ} [Fact q.Prime] (S : Sg (kp L)) (ρ : FunctionFieldGaloisGroup (kp L) → GL (Fin n) (kl q)) (N : ℕ) (c : Qb)
    (R : Qb → Qb → Rep n (Ol q)) : Prop :=
  ∀ (a : Qb) (pl : MoretBaillyTheory.PlaceOverPoint₂ a) (k : Fld), a ^ N ≠ c → FiniteDimensional ℚ k → L ≤ k → a ∈ k →
    IsHom (Gal k) (red (R c a)) ∧ Sm (Gal k) (red (R c a)) ∧ ∃ X : GL (Fin n) (kl q),
      ∀ g, MemPlaceDecompositionGroup pl g → S.σ g ∈ Gal k → ρ g = X * red (R c a) (S.σ g) * X⁻¹
structure IsTransportedFamily {q : ℕ} [Fact q.Prime] (A : PolarisedRepWithAdjoint S L n (kl q)) (N : ℕ) (c : Qb) (R : Qb → Qb → Rep n (Ol q))
    (om : G →* (kl q)ˣ) : Prop where
  opn : ∃ T : Finset Kb, ∀ h : FunctionFieldGaloisGroup (kp L), (∀ z ∈ T, h.1 z = z) → S.σ h ∈ Gal L ∧ A.ρ h = 1 ∧ A.lam h = 1
  spc : Spc S A.ρ N c R
  lamD : ∀ (a : Qb) (pl : MoretBaillyTheory.PlaceOverPoint₂ a), a ^ N ≠ c → ∀ g, MemPlaceDecompositionGroup pl g → S.σ g ∈ Gal L → A.lam g = om (S.σ g)
structure IsTargetRep {q : ℕ} [Fact q.Prime] (B : PolarisedRepWithAdjoint S L n (kl q)) (T : Rep n (kl q)) (om : G →* (kl q)ˣ) : Prop where
  hρ : ∀ h, S.σ h ∈ Gal L → B.ρ h = T (S.σ h)
  hl : ∀ h, S.σ h ∈ Gal L → B.lam h = om (S.σ h)
  hom : IsHom (Gal L) T
  sm : Sm (Gal L) T
def IsProjRational {K : Type} [Field K] (p : ℕ) (M : GL (Fin n) K) : Prop := ∃ μ : Kˣ, C.Fix p ((μ : K) • M.val)
structure TransportedGoursatData {p l : ℕ} [Fact p.Prime] [Fact l.Prime] (Ap : PolarisedRepWithAdjoint S L n (kl p)) (Al : PolarisedRepWithAdjoint S L n (kl l)) : Prop where
  rat : ∀ h, S.σ h ∈ Gal L → IsProjRational p (Ap.ρ h)
  isProjRationalOutside : ∀ h, S.σ h ∉ Gal L → IsProjRational p (Ap.J h)
  sur : ∀ M : GL (Fin n) (kl p), IsProjRational p M → ∃ k, S.σ k = 1 ∧ ⇑(Ap.Ad k) = C.inn M.val
  goursat_joint_surjective : ∀ k₁ k₂, S.σ k₁ = 1 → S.σ k₂ = 1 → ∃ k, S.σ k = 1 ∧ Ap.Ad k = Ap.Ad k₁ ∧ Al.Ad k = Al.Ad k₂
def HasReferencePoint {p : ℕ} [Fact p.Prime] (A B : PolarisedRepWithAdjoint S L n (kl p)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (Hs : Set G) : Prop :=
  ∃ Z : GL (Fin n) (kl p), C.Fix p Z.val ∧
    ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ Hs → ⇑(A.Ad g) ∘ C.inn Z.val = C.inn Z.val ∘ ⇑(B.Ad g)
end
def IrG {N n u q : ℕ} [Fact q.Prime] {j : Qb →+* Ql q} {J : Jac q j} (F : Fam N n u q j J) : Prop :=
  ∀ V : Submodule (kl q) (Fin n → kl q), (∀ g, Geo g → ∀ v ∈ V, (F.rhob g).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤
def SpecialisationStatement : Prop := ∀ (N n u q : ℕ) [Fact q.Prime] (j : Qb →+* Ql q) (J : Jac q j) (F : Fam N n u q j J) (L : Fld)
  (c : Qb) (S : Sg (kp L)) (Θ : ConjugationTransport N n u L c S) (Y : GL (Fin n) (kl q)), Par N n u → K0 N n u ≤ L → c ∈ kp L →
  c ≠ 0 → Spc S (fun h => Y⁻¹ * F.rhob (Θ.g h) * Y) N c F.R
def MatrixPolarisation {N n u q : ℕ} [Fact q.Prime] {j : Qb →+* Ql q} {J : Jac q j} (F : Fam N n u q j J) : Prop :=
  ∀ (h : GK) (σ : G) (a : ZMod N), Over h σ → MemPowersMod N n u a → ActsOnRootsOfUnityByPow N σ (-a) → h tt ^ N = tt ^ N →
    ∃ (lam : GK → (kl q)ˣ) (Jm : GL (Fin n) (kl q)),
      (∀ g g', ScalesParameterByRootOfUnity N n u g → ScalesParameterByRootOfUnity N n u g' → lam (g * g') = lam g * lam g') ∧
      (∀ g, ScalesParameterByRootOfUnity N n u g → lam (h * g * h⁻¹) = lam g) ∧
      (∀ (t0 : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ t0) g (σ' : G) (b : ZMod q), (t0 = 0 ∨ t0 ^ N ≠ 1) → ScalesParameterByRootOfUnity N n u g →
        MoretBaillyTheory.DecOn p g Set.univ σ' → ActsOnRootsOfUnityByPow q σ' b → (lam g : kl q) * ((b.val : ℕ) : kl q) ^ (N - 2) = 1) ∧
      ∀ g, ScalesParameterByRootOfUnity N n u g → (F.rhob (h * g * h⁻¹)).val = (lam g : kl q) • (Jm.val * ((F.rhob g)⁻¹.val)ᵀ * Jm⁻¹.val)
def TargetRepModL : Prop := ∀ (N n q : ℕ) [Fact q.Prime] (L : Fld) (S : Sg (kp L)) (c : Qb) (R : Qb → Qb → Rep n (Ol q))
  (om : G →* (kl q)ˣ) (A : PolarisedRepWithAdjoint S L n (kl q)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)), 0 < N → c ≠ 0 → CM (kp L) L → IsTransportedFamily A N c R om →
  ∃ (B : PolarisedRepWithAdjoint S L n (kl q)) (X : GL (Fin n) (kl q)), IsTargetRep B (fun τ => X * red (R c 0) τ * X⁻¹) om ∧
    (∀ h, MemPlaceDecompositionGroup p0 h → S.σ h ∈ Gal L → A.ρ h = X * red (R c 0) (S.σ h) * X⁻¹) ∧
    ∀ h h', MemPlaceDecompositionGroup p0 h' → S.σ h' = S.σ h → B.Ad h = A.Ad h'
def KeyPolarisedMatching : Prop := ∀ (n p l : ℕ) [Fact p.Prime] [Fact l.Prime] (L : Fld) (S : Sg (kp L)) (Ap Bp : PolarisedRepWithAdjoint S L n (kl p))
  (Al Bl : PolarisedRepWithAdjoint S L n (kl l)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)), TransportedGoursatData Ap Al → (∀ h, S.σ h ∈ Gal L → IsProjRational p (Bp.ρ h)) →
  (∀ h, S.σ h ∉ Gal L → IsProjRational p (Bp.J h)) → (∀ h h', MemPlaceDecompositionGroup p0 h' → S.σ h' = S.σ h → Bl.Ad h = Al.Ad h') →
  (∀ h, ∃ k, S.σ k = 1 ∧ Ap.Ad h = Ap.Ad k * Bp.Ad h ∧ Al.Ad h = Al.Ad k * Bl.Ad h) ∧
  ∀ Hs, HasReferencePoint Ap Bp p0 Hs → ∃ k, S.σ k = 1 ∧ Al.Ad k = 1 ∧ ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ Hs →
    Ap.Ad g * Ap.Ad k = Ap.Ad k * Bp.Ad g ∧ Al.Ad g * Al.Ad k = Al.Ad k * Bl.Ad g
def ReferencePointLocal : Prop := ∀ (N n p : ℕ) [Fact p.Prime] (L : Fld) (S : Sg (kp L)) (c : Qb) (R : Qb → Qb → Rep n (Ol p))
  (om : G →* (kl p)ˣ) (A B : PolarisedRepWithAdjoint S L n (kl p)) (ρb : Rep n (kl p)) (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (P : Ideal Zb),
  0 < N → c ≠ 0 → CM (kp L) L → IsTransportedFamily A N c R om → IsTargetRep B ρb om → loc (kp L) P ≤ Gal L →
  (∀ g ∈ Dec P ⊓ Gal L, (∃ a : kl p, (ρb g).val = a • 1) ∧ ∃ a : kl p, (red (R c 0) g).val = a • 1) →
  HasReferencePoint A B p0 (loc (kp L) P)
end DworkFamily.R
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
def IsOpenGaloisSubgroup {F : Fld} (K : Subgroup (FunctionFieldGaloisGroup F)) : Prop := ∃ T : Finset Kb, ∀ h : FunctionFieldGaloisGroup F, (∀ z ∈ T, h.1 z = z) → h ∈ K
def OpenSubgroupFiniteIndex₂ : Prop := ∀ (F : Fld) (K : Subgroup (FunctionFieldGaloisGroup F)), IsOpenGaloisSubgroup K → K.FiniteIndex
def PlaceRepresentativesExist : Prop := ∀ (p l : ℕ) (L : Fld) (D : Set (Ideal Zb)), l.Prime → FiniteDimensional ℚ (kp L) → IsSplitPlaceSetAwayFromEll p L D →
  ∃ Ss : Finset (Ideal Zb), (∀ P ∈ Ss, P.IsMaximal ∧ (P ∈ D ∨ (l : Zb) ∈ P)) ∧
    (∀ P ∈ Ss, ∀ P' ∈ Ss, Same (kp L) P P' → P = P') ∧
    ∀ P' : Ideal Zb, P'.IsMaximal → (P' ∈ D ∨ (l : Zb) ∈ P') → ∃ P ∈ Ss, ∃ s ∈ Gal (kp L), P' = s • P
def GoodParameterAtPrime : Prop := ∀ (N : ℕ) (P : Ideal Zb) (s : G) (a c : Qb), 0 < N → P.IsMaximal →
  (∀ O, EllipticTateModule.IsValuationRingOf O P → O.valuation (s⁻¹ a) < 1) → UnitAt (s • P) c → IntAt (s • P) a ∧ UnitAt (s • P) (a ^ N - c)
def ResidualMatchingConclusion : Prop := ∀ (N n q : ℕ) [Fact q.Prime] (L M : Fld) (S : Sg (kp L)) (c a : Qb) (R : Qb → Qb → Rep n (Ol q))
  (om : G →* (kl q)ˣ) (A B : PolarisedRepWithAdjoint S L n (kl q)) (T : Rep n (kl q)) (pb : MoretBaillyTheory.PlaceOverPoint₂ a), 0 < n → CM (kp L) L →
  kp L ≤ M → TR M → a ∈ M → a ^ N ≠ c → IsTransportedFamily A N c R om → IsTargetRep B T om →
  (∀ g, MemPlaceDecompositionGroup pb g → S.σ g ∈ Gal M → A.Ad g = B.Ad g) →
  ∃ η : G → (kl q)ˣ, IsConjDualFiniteOrderChar (M ⊔ L) η ∧ Iso (Gal (M ⊔ L)) (TensorProductLifting.tw T η) (red (R c a)) ∧
    ∀ g, MemPlaceDecompositionGroup pb g → S.σ g ∈ Gal (M ⊔ L) → (A.ρ g).val = (η (S.σ g) : kl q) • (T (S.σ g)).val
def TwistingCharacterTrivial : Prop := ∀ (n q : ℕ) [Fact q.Prime] (L : Fld) (S : Sg (kp L)) (A : PolarisedRepWithAdjoint S L n (kl q)) (T : Rep n (kl q))
  (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (K : Subgroup (FunctionFieldGaloisGroup (kp L))) (w w0 g g₂ : FunctionFieldGaloisGroup (kp L)) (e : (kl q)ˣ), 0 < n → CM (kp L) L →
  (∀ h, MemPlaceDecompositionGroup p0 h → S.σ h ∈ Gal L → A.ρ h = T (S.σ h)) → (∀ h ∈ K, S.σ h ∈ Gal L ∧ A.ρ h = 1) →
  MemPlaceDecompositionGroup p0 w0 → S.σ w0 = S.σ w → A.Ad w = A.Ad w0 → MemPlaceDecompositionGroup p0 g₂ → S.σ g₂ ∈ Gal L →
  S.σ g = S.σ w * S.σ g₂ * (S.σ w)⁻¹ → g⁻¹ * (w * g₂ * w⁻¹) ∈ K →
  (A.ρ g).val = (e : kl q) • (T (S.σ g)).val → e = 1
def TwistCharacterUnramified : Prop := ∀ (n q : ℕ) [Fact q.Prime] (L : Fld) (S : Sg (kp L)) (A B : PolarisedRepWithAdjoint S L n (kl q)) (T : Rep n (kl q))
  (om : G →* (kl q)ˣ) (K : Subgroup (FunctionFieldGaloisGroup (kp L))) (w g g₂ : FunctionFieldGaloisGroup (kp L)) (e : (kl q)ˣ) (W : GL (Fin n) (kl q)) (m : ℕ),
  0 < n → CM (kp L) L → IsTargetRep B T om → (∀ h ∈ K, S.σ h ∈ Gal L ∧ A.ρ h = 1) → S.σ g₂ ∈ Gal L →
  A.ρ g₂ = W * T (S.σ g₂) * W⁻¹ → A.lam g₂ = om (S.σ g₂) →
  S.σ g = S.σ w * S.σ g₂ * (S.σ w)⁻¹ → g⁻¹ * (w * g₂ * w⁻¹) ∈ K →
  (A.ρ g).val = (e : kl q) • (T (S.σ g)).val → Nat.Coprime m n → T (S.σ g) ^ m = 1 → e = 1
end DworkFamily.R
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace C

def tI {n : ℕ} {K : Type} [Field K] : GL (Fin n) K →* GL (Fin n) K where
  toFun A := ⟨A⁻¹.valᵀ, A.valᵀ, by rw [← Matrix.transpose_mul, ← Units.val_mul]; simp,
    by rw [← Matrix.transpose_mul, ← Units.val_mul]; simp⟩
  map_one' := by
    apply Units.ext
    show ((1 : GL (Fin n) K)⁻¹.val)ᵀ = 1
    simp
  map_mul' A B := by
    apply Units.ext
    show (A * B)⁻¹.valᵀ = A⁻¹.valᵀ * B⁻¹.valᵀ
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

lemma pm_one {Γ U : Type} [Group Γ] [Group U] (H : Subgroup Γ) (f : Γ → U)
    (hm : ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a * f b) : f 1 = 1 := by
  have := hm 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact left_eq_mul.mp this

lemma map_inv_of_map_mul_on_subgroup₂ {Γ U : Type} [Group Γ] [Group U] (H : Subgroup Γ) (f : Γ → U)
    (hm : ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a * f b) {t : Γ} (ht : t ∈ H) : f t⁻¹ = (f t)⁻¹ := by
  have := hm t ht t⁻¹ (H.inv_mem ht)
  rw [mul_inv_cancel, pm_one H f hm] at this
  exact eq_inv_of_mul_eq_one_right this.symm

lemma map_conj_of_map_mul_on_subgroup {Γ U : Type} [Group Γ] [Group U] (H : Subgroup Γ) (f : Γ → U)
    (hm : ∀ a ∈ H, ∀ b ∈ H, f (a * b) = f a * f b) {t g : Γ} (ht : t ∈ H) (hg : g ∈ H) :
    f (t * g * t⁻¹) = f t * f g * (f t)⁻¹ := by
  rw [hm _ (H.mul_mem ht hg) _ (H.inv_mem ht), hm _ ht _ hg, map_inv_of_map_mul_on_subgroup₂ H f hm ht]

lemma comm_conj {n : ℕ} {K : Type} [Field K] (Y R : GL (Fin n) K) (M : Matrix (Fin n) (Fin n) K)
    (h : M * (Y⁻¹ * R * Y).val = (Y⁻¹ * R * Y).val * M) :
    (Y.val * M * Y⁻¹.val) * R.val = R.val * (Y.val * M * Y⁻¹.val) := by
  have h1 : Y.val * Y⁻¹.val = 1 := by rw [← Units.val_mul]; simp
  have h2 : Y⁻¹.val * Y.val = 1 := by rw [← Units.val_mul]; simp
  simp only [Units.val_mul] at h
  calc (Y.val * M * Y⁻¹.val) * R.val = Y.val * (M * (Y⁻¹.val * R.val * Y.val)) * Y⁻¹.val := by
        simp only [mul_assoc, h1, mul_one]
    _ = Y.val * ((Y⁻¹.val * R.val * Y.val) * M) * Y⁻¹.val := by rw [h]
    _ = R.val * (Y.val * M * Y⁻¹.val) := by
        simp only [← mul_assoc, h1, one_mul]

lemma one_smul_eq {n : ℕ} {K : Type} [Field K] (hn : 0 < n) (a : K)
    (h : (1 : Matrix (Fin n) (Fin n) K) = a • 1) : a = 1 := by
  have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
  simpa using this.symm

lemma pol_core {n : ℕ} {K : Type} [Field K] (Y Jm Rt Rg X : GL (Fin n) K) (l : K)
    (hX : X.val = l • (Jm.val * ((Rt * Rg * Rt⁻¹)⁻¹.val)ᵀ * Jm⁻¹.val)) :
    (Y⁻¹ * X * Y).val = l • ((Y⁻¹ * Jm * tI Rt * tI Y).val * (Y⁻¹ * Rg * Y)⁻¹.valᵀ *
      (Y⁻¹ * Jm * tI Rt * tI Y)⁻¹.val) := by
  have e : Y⁻¹ * (Jm * tI (Rt * Rg * Rt⁻¹) * Jm⁻¹) * Y =
      (Y⁻¹ * Jm * tI Rt * tI Y) * tI (Y⁻¹ * Rg * Y) * (Y⁻¹ * Jm * tI Rt * tI Y)⁻¹ := by
    simp only [map_mul, map_inv]
    group
  rw [Units.val_mul, Units.val_mul, hX, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  exact congrArg Units.val e

lemma fix_gens {L : Fld} (hL : FiniteDimensional ℚ L) : ∃ T : Finset Qb, ∀ τ : G, (∀ x ∈ T, τ x = x) → τ ∈ Gal L := by
  have fg : L.FG := L.fg_of_fg_toSubalgebra ((Subalgebra.fg_iff_finiteType _).2 inferInstance)
  obtain ⟨T, hT⟩ := fg
  refine ⟨T, fun τ hτ => ?_⟩
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  rw [← hT] at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hτ x hx
  | algebraMap x => exact τ.commutes x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

lemma conj_in {L : Fld} {S : Sg (kp L)} (cm : CM (kp L) L) (s g : FunctionFieldGaloisGroup (kp L)) (hg : S.σ g ∈ Gal L) :
    S.σ (s * g * s⁻¹) ∈ Gal L := by
  by_cases hs : S.σ s ∈ Gal L
  · rw [map_mul, map_mul, map_inv]
    exact (Gal L).mul_mem ((Gal L).mul_mem hs hg) ((Gal L).inv_mem hs)
  · have h1 : S.σ (s * g) ∉ Gal L := fun h => hs (by
      have := (Gal L).mul_mem h ((Gal L).inv_mem hg)
      simpa using this)
    have h2 : S.σ s⁻¹ ∉ Gal L := fun h => hs (by
      have := (Gal L).inv_mem h
      simpa using this)
    have := cm.two _ (S.mem (s * g)) _ (S.mem s⁻¹) h1 h2
    rwa [← map_mul] at this

lemma cross {L : Fld} {S : Sg (kp L)} (cm : CM (kp L) L) {h₀ s : FunctionFieldGaloisGroup (kp L)} (h0 : S.σ h₀ ∉ Gal L)
    (hs : S.σ s ∉ Gal L) : S.σ (h₀⁻¹ * s) ∈ Gal L := by
  have h2 : S.σ h₀⁻¹ ∉ Gal L := fun h => h0 (by
    have := (Gal L).inv_mem h
    simpa using this)
  have := cm.two _ (S.mem h₀⁻¹) _ (S.mem s) h2 hs
  rwa [← map_mul] at this

end C
end DworkFamily.R
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace F

lemma constEmbedding_mul (a b : Qb) : kc (a * b) = kc a * kc b := by simp [kc]
lemma constEmbedding_one : kc 1 = 1 := by simp [kc]

lemma ex_Θ {γ : Qb} (h0 : γ ≠ 0) : ∃ Θ : GK, ∀ q : Qb[X],
    Θ (algebraMap Qb[X] Kb q) = algebraMap Qb[X] Kb (q.comp (C γ * X)) := by
  have comp2 : ∀ (q : Qb[X]) (a b : Qb), a * b = 1 → (q.comp (C a * X)).comp (C b * X) = q := by
    intro q a b hab
    rw [comp_assoc]
    have : (C a * X : Qb[X]).comp (C b * X) = X := by
      simp only [mul_comp, C_comp, X_comp]
      rw [← mul_assoc, ← C_mul, hab, C_1, one_mul]
    rw [this, comp_X]
  let θ : Qb[X] ≃+* Qb[X] :=
    { toFun := fun q => q.comp (C γ * X)
      invFun := fun q => q.comp (C γ⁻¹ * X)
      left_inv := fun q => comp2 q γ γ⁻¹ (mul_inv_cancel₀ h0)
      right_inv := fun q => comp2 q γ⁻¹ γ (inv_mul_cancel₀ h0)
      map_mul' := fun a b => mul_comp a b _
      map_add' := fun a b => add_comp }
  obtain ⟨g, hg⟩ := (MoretBaillyTheory.placeExtension_holds Qb).2.2.2 θ
  exact ⟨g, hg⟩

lemma geo_poly {k : GK} (hk : Geo k) (q : Qb[X]) : k (algebraMap Qb[X] Kb q) = algebraMap Qb[X] Kb q := by
  have : ((k : Kb →+* Kb).comp (algebraMap Qb[X] Kb)) = algebraMap Qb[X] Kb := by
    apply Polynomial.ringHom_ext
    · intro x
      exact hk.1 x
    · exact hk.2
  exact congrArg (fun f : Qb[X] →+* Kb => f q) this

def gT (Θ : GK) (E : Fld) : FunctionFieldGaloisGroup E →* GK where
  toFun h := Θ * h.1 * Θ⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_assoc]

lemma galoisConj_apply (Θ : GK) (E : Fld) (h : FunctionFieldGaloisGroup E) (y : Kb) : gT Θ E h y = Θ (h.1 (Θ.symm y)) := rfl

lemma galois_fixes_variable₂ {E : Fld} (h : FunctionFieldGaloisGroup E) : h.1 tt = tt := by
  have := h.2 (X : E[X])
  simpa [tt] using this

end F

open F in
theorem gm : ConjugationTransportExists := by
  intro img N n u L c S par hK hc hc0
  have hN : 0 < N := by have := par.three; omega
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq c hN
  have h0 : γ ≠ 0 := by
    rintro rfl
    exact hc0 (by rw [← hγ, zero_pow hN.ne'])
  obtain ⟨Θ, hΘ⟩ := ex_Θ h0
  have hΘc : ∀ x, Θ (kc x) = kc x := fun x => by
    simp only [kc]
    rw [hΘ, C_comp]
  have hΘt : Θ tt = kc γ * tt := by
    simp only [tt, kc]
    rw [hΘ, X_comp, map_mul]
  have hΘc' : ∀ x, Θ.symm (kc x) = kc x := fun x => by
    rw [RingEquiv.symm_apply_eq, hΘc]
  have hΘt' : Θ.symm tt = kc γ⁻¹ * tt := by
    rw [RingEquiv.symm_apply_eq, map_mul, hΘc, hΘt, ← mul_assoc, ← constEmbedding_mul,
      inv_mul_cancel₀ h0, constEmbedding_one, one_mul]
  have ovr : ∀ h : FunctionFieldGaloisGroup (kp L), Over (gT Θ (kp L) h) (S.σ h) := fun h x => by
    rw [galoisConj_apply, hΘc', S.act, hΘc]
  have ht : ∀ h : FunctionFieldGaloisGroup (kp L), gT Θ (kp L) h tt = kc (γ / S.σ h γ) * tt := fun h => by
    rw [galoisConj_apply, hΘt', map_mul, S.act, galois_fixes_variable₂, map_mul, hΘc, hΘt, ← mul_assoc, ← constEmbedding_mul, map_inv₀,
      div_eq_mul_inv, mul_comm γ]
  have hfix : ∀ h : FunctionFieldGaloisGroup (kp L), S.σ h c = c := fun h => (S.mem h) ⟨c, hc⟩
  have hz : ∀ h : FunctionFieldGaloisGroup (kp L), (γ / S.σ h γ) ^ N = 1 := fun h => by
    rw [div_pow, ← map_pow, hγ, hfix, div_self hc0]
  refine ⟨⟨γ, gT Θ (kp L), hγ, ovr, ht, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro h hσ
    obtain ⟨a, ha, hO⟩ := G.k0a N n u par (S.σ h) (Gal_anti hK hσ)
    exact ⟨S.σ h, a, γ / S.σ h γ, ovr h, ha, hO, hz h, ht h⟩
  · intro h hσ
    refine ⟨?_, ?_⟩
    · have := ovr h
      rwa [hσ] at this
    · rw [ht, hσ]
      simp [div_self h0, constEmbedding_one]
  · intro k hk
    have hg : MoretBaillyTheory.Geo (Θ⁻¹ * k * Θ : GK) := fun q => by
      show Θ.symm (k (Θ (algebraMap Qb[X] Kb q))) = _
      rw [hΘ, geo_poly hk, ← hΘ, RingEquiv.symm_apply_apply]
    refine ⟨⟨Θ⁻¹ * k * Θ, fun q => hg _⟩, (S.geo _).1 hg, ?_⟩
    show Θ * (Θ⁻¹ * k * Θ) * Θ⁻¹ = k
    group
  · intro T
    refine ⟨T.image Θ.symm, fun h hT y hy => ?_⟩
    rw [galoisConj_apply, hT _ (Finset.mem_image_of_mem _ hy), RingEquiv.apply_symm_apply]
  · intro a pl
    obtain ⟨p', hp'⟩ := img Θ (RingEquiv.refl _) a (a / γ) pl (fun q => by
      refine ⟨q.comp (C γ⁻¹ * X), ?_, ?_⟩
      · rw [hΘ, comp_assoc]
        have : (C γ⁻¹ * X : Qb[X]).comp (C γ * X) = X := by
          simp only [mul_comp, C_comp, X_comp]
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ h0, C_1, one_mul]
        rw [this, comp_X]
      · show eval a (q.comp (C γ⁻¹ * X)) = _
        rw [eval_comp, eval_mul, eval_C, eval_X, div_eq_mul_inv, mul_comm])
    refine ⟨p', fun h hs => ⟨fun z => ?_, fun x _ => ovr h x⟩⟩
    rw [galoisConj_apply, hp', hs]
    have := hp' (Θ.symm z)
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm
end DworkFamily.R
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace G
variable {N n u q : ℕ} [Fact q.Prime] {j : Qb →+* Ql q} {J : Jac q j}

lemma red_conj {R R' : Rep n (Ol q)} {W : GL (Fin n) (Ol q)} {s : G} (h : R' s = W * R s * W⁻¹) :
    red R' s = rd W * red R s * (rd W)⁻¹ := by
  show Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol q)) (R' s) = _
  rw [h, map_mul, map_mul, map_inv]
  rfl

end G

theorem spc : SpecialisationStatement := by
  intro N n u q _ j J F L c S Θ Y hP hK hc hc0 a pl k ha hfd hLk hak
  have hck : c ∈ k := hLk ((inf_le_left : kp L ≤ L) hc)
  have hKk : K0 N n u ≤ k := hK.trans hLk
  have hrep := F.rep k c a hfd hKk hck hak hc0 ha
  have hGal : ∀ s, s ∈ Gal k → s ∈ Gal L := fun s hs =>
    IntermediateField.fixingSubgroup_antitone hLk hs
  refine ⟨fun x hx y hy => ?_, PolarisedDeformation.th2.sm_red_of_isRep hrep, ?_⟩
  · show Matrix.GeneralLinearGroup.map (IsLocalRing.residue (Ol q)) (F.R c a (x * y)) = _
    rw [hrep.1 x hx y hy, map_mul]
    rfl
  have hN : N ≠ 0 := by have := hP.three; omega
  have hγ0 : Θ.γ ≠ 0 := by
    intro h
    have := Θ.hγ
    rw [h, zero_pow hN] at this
    exact hc0 this.symm
  obtain ⟨p', hp'⟩ := Θ.plc a pl
  by_cases ha0 : a = 0
  · subst ha0
    obtain ⟨p, hp⟩ : ∃ p : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb), ∀ h, MemPlaceDecompositionGroup pl h → MoretBaillyTheory.DecOn p (Θ.g h) Set.univ (S.σ h) := by
      have key : ∀ (b : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ b), b = 0 →
          (∀ h, MemPlaceDecompositionGroup pl h → MoretBaillyTheory.DecOn p (Θ.g h) Set.univ (S.σ h)) →
          ∃ p : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb), ∀ h, MemPlaceDecompositionGroup pl h → MoretBaillyTheory.DecOn p (Θ.g h) Set.univ (S.σ h) := by
        rintro b p rfl h
        exact ⟨p, h⟩
      exact key _ p' (zero_div _) hp'
    obtain ⟨X, hX⟩ := F.spec0 p
    obtain ⟨W, hW⟩ := F.v0c k c Θ.γ hfd hKk hck Θ.hγ hc0
    refine ⟨Y⁻¹ * X * (rd W)⁻¹, fun g hg hgk => ?_⟩
    show Y⁻¹ * F.rhob (Θ.g g) * Y = _
    rw [hX (Θ.g g) (S.σ g) _ (Θ.in0 g (hGal _ hgk)) (hp g hg) (Θ.ht g),
      G.red_conj (R := fun σ => F.V0 σ (Θ.γ / σ Θ.γ)) (hW _ hgk)]
    have hr : red (fun σ => F.V0 σ (Θ.γ / σ Θ.γ)) (S.σ g) = rd (F.V0 (S.σ g) (Θ.γ / S.σ g Θ.γ)) := rfl
    rw [hr]
    group
  · have ht0 : a / Θ.γ ≠ 0 := div_ne_zero ha0 hγ0
    have ht1 : (a / Θ.γ) ^ N ≠ 1 := by
      rw [div_pow, Θ.hγ]
      intro h
      exact ha ((div_eq_one_iff_eq hc0).1 h)
    obtain ⟨X, hX⟩ := F.spec _ p' ht0 ht1
    have e : ((a / Θ.γ) ^ N)⁻¹ = c / a ^ N := by rw [div_pow, Θ.hγ, inv_div]
    rw [e] at hX
    obtain ⟨W, hW⟩ := F.scale₃ k (c / a ^ N) 1 a hfd hKk (div_mem hck (pow_mem hak N)) k.one_mem hak ha0
    rw [div_mul_cancel₀ _ (pow_ne_zero N ha0), one_mul] at hW
    refine ⟨Y⁻¹ * X * (rd W)⁻¹, fun g hg hgk => ?_⟩
    show Y⁻¹ * F.rhob (Θ.g g) * Y = _
    rw [hX (Θ.g g) (S.σ g) (Θ.in0 g (hGal _ hgk)) (hp' g hg), G.red_conj (hW _ hgk)]
    group
end DworkFamily.R
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace I
section lin
variable {n : ℕ} {K : Type} [Field K]

lemma unit_det (U : GL (Fin n) K) : IsUnit U.val.det :=
  (Matrix.isUnit_iff_isUnit_det _).1 U.isUnit

lemma inn_eq_id_of_scalar (U : GL (Fin n) K) {a : K} (ha : U.val = a • 1) : C.inn U.val = id := by
  funext M
  have hc : U.val * M = M * U.val := by rw [ha]; simp
  simp only [C.inn, id]
  rw [hc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (unit_det U), Matrix.mul_one]

lemma out_smul (J : Mat n K) (hJ : IsUnit J.det) {a : K} (ha : a ≠ 0) : C.out (a • J) = C.out J := by
  have hi : (a • J)⁻¹ = a⁻¹ • J⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [smul_mul_smul_comm, mul_inv_cancel₀ ha, one_smul, Matrix.mul_nonsing_inv _ hJ]
  funext M
  simp only [C.out, hi, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]

lemma innerAut_outerAut (Z J : Mat n K) (hZ : IsUnit Z.det) (M : Mat n K) :
    C.inn Z (C.out J M) = C.out (Z * J * Zᵀ) (C.inn Z M) := by
  have hZt : IsUnit Zᵀ.det := by rwa [Matrix.det_transpose]
  have h1 : Zᵀ * Zᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv _ hZt
  simp only [C.inn, C.out, Matrix.transpose_mul, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
    Matrix.mul_neg, Matrix.neg_mul]
  rw [← Matrix.transpose_nonsing_inv] at h1
  congr 1
  calc Z * (J * Mᵀ * J⁻¹) * Z⁻¹ = Z * J * (1 * Mᵀ * 1) * J⁻¹ * Z⁻¹ := by
        simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    _ = _ := by
        rw [← h1]
        simp only [Matrix.mul_assoc]
end lin
section st
variable {F : Fld} {a : Qb} {pl : MoretBaillyTheory.PlaceOverPoint₂ a} {g h : FunctionFieldGaloisGroup F}
lemma st_mul (hg : MemPlaceDecompositionGroup pl g) (hh : MemPlaceDecompositionGroup pl h) : MemPlaceDecompositionGroup pl (g * h) := fun z => by
  have e : (g * h).1 z = g.1 (h.1 z) := rfl
  rw [e, hg, hh]
lemma st_inv (hg : MemPlaceDecompositionGroup pl g) : MemPlaceDecompositionGroup pl g⁻¹ := fun z => by
  have e : g.1 (g⁻¹.1 z) = z := by
    have e' : (g * g⁻¹).1 z = z := by simp
    exact e'
  rw [← hg, e]
end st
section pr
variable {L : Fld} {S : Sg (kp L)} {n : ℕ} {K : Type} [Field K]

lemma ad_one (A : PolarisedRepWithAdjoint S L n K) {g : FunctionFieldGaloisGroup (kp L)} (hm : S.σ g ∈ Gal L) {a : K} (ha : (A.ρ g).val = a • 1) :
    A.Ad g = 1 := by
  apply DFunLike.coe_injective
  rw [A.adi g hm, inn_eq_id_of_scalar _ ha]
  rfl

lemma ad_eq (A : PolarisedRepWithAdjoint S L n K) {g g0 : FunctionFieldGaloisGroup (kp L)} (h : A.Ad (g0⁻¹ * g) = 1) : A.Ad g = A.Ad g0 := by
  rw [map_mul, map_inv] at h
  exact (inv_mul_eq_one.1 h).symm
end pr
section tf
variable {N p : ℕ} [Fact p.Prime] {L : Fld} {S : Sg (kp L)} {n : ℕ} {c : Qb} {R : Qb → Qb → Rep n (Ol p)}
  {om : G →* (kl p)ˣ}

lemma hom_one {H : Subgroup G} {r : Rep n (kl p)} (h : IsHom H r) : r 1 = 1 := by
  have := h 1 H.one_mem 1 H.one_mem
  rw [one_mul] at this
  exact left_eq_mul.1 this

lemma isHom_red_and_exists_conj {A : PolarisedRepWithAdjoint S L n (kl p)} (tf : IsTransportedFamily A N c R om) (hN : 0 < N) (hc : c ≠ 0) (cm : CM (kp L) L)
    (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) : IsHom (Gal L) (red (R c 0)) ∧ ∃ X : GL (Fin n) (kl p),
      ∀ g, MemPlaceDecompositionGroup p0 g → S.σ g ∈ Gal L → A.ρ g = X * red (R c 0) (S.σ g) * X⁻¹ := by
  have h0 : (0 : Qb) ^ N ≠ c := by rw [zero_pow hN.ne']; exact hc.symm
  obtain ⟨h1, -, X, hX⟩ := tf.spc 0 p0 L h0 cm.fd le_rfl L.zero_mem
  exact ⟨h1, X, hX⟩

lemma adjoint_eq_one_at_zero_place {A : PolarisedRepWithAdjoint S L n (kl p)} (tf : IsTransportedFamily A N c R om) (hN : 0 < N) (hc : c ≠ 0) (cm : CM (kp L) L)
    {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {g : FunctionFieldGaloisGroup (kp L)} (hg : MemPlaceDecompositionGroup p0 g) (h1 : S.σ g = 1) : A.Ad g = 1 := by
  obtain ⟨hh, X, hX⟩ := isHom_red_and_exists_conj tf hN hc cm p0
  have hm : S.σ g ∈ Gal L := h1 ▸ (Gal L).one_mem
  have e : A.ρ g = 1 := by rw [hX g hg hm, h1, hom_one hh]; simp
  exact ad_one A hm (a := 1) (by rw [e]; simp)

lemma targetRep_adjoint_eq_one {B : PolarisedRepWithAdjoint S L n (kl p)} {T : Rep n (kl p)} (tg : IsTargetRep B T om) {g : FunctionFieldGaloisGroup (kp L)}
    (h1 : S.σ g = 1) : B.Ad g = 1 := by
  have hm : S.σ g ∈ Gal L := h1 ▸ (Gal L).one_mem
  have e : B.ρ g = 1 := by rw [tg.hρ g hm, h1, hom_one tg.hom]
  exact ad_one B hm (a := 1) (by rw [e]; simp)
end tf
lemma fix_one {K : Type} [Field K] {n : ℕ} (p : ℕ) [Fact p.Prime] : C.Fix p ((1 : GL (Fin n) K)).val := by
  intro i j
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  by_cases h : i = j <;> simp [h, hp]
end I
open I

protected theorem rfl : ReferencePointLocal := by
  intro N n p _ L S c R om A B ρb p0 P hN hc cm tf tg hle hsc
  refine ⟨1, fix_one p, fun g hst hσ => ?_⟩
  have hm : S.σ g ∈ Gal L := hle hσ
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hsc _ (⟨hσ.1, hm⟩ : S.σ g ∈ Dec P ⊓ Gal L)
  obtain ⟨-, X, hX⟩ := isHom_red_and_exists_conj tf hN hc cm p0
  have e1 : A.Ad g = 1 := by
    refine ad_one A hm (a := b) ?_
    rw [hX g hst hm]
    have : (X * red (R c 0) (S.σ g) * X⁻¹).val = X.val * (red (R c 0) (S.σ g)).val * X⁻¹.val := rfl
    rw [this, hb]
    simp
  have e2 : B.Ad g = 1 := by
    refine ad_one B hm (a := a) ?_
    rw [tg.hρ g hm, ha]
  rw [e1, e2]
  rfl

end DworkFamily.R
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace J
variable {F : Fld} {a : Qb} {pl : MoretBaillyTheory.PlaceOverPoint₂ a}

lemma MemPlaceDecompositionGroup₂.mul {x y : FunctionFieldGaloisGroup F} (hx : MemPlaceDecompositionGroup pl x) (hy : MemPlaceDecompositionGroup pl y) : MemPlaceDecompositionGroup pl (x * y) := fun z =>
  (hx (y.1 z)).trans (hy z)

lemma MemPlaceDecompositionGroup₂.inv {x : FunctionFieldGaloisGroup F} (hx : MemPlaceDecompositionGroup pl x) : MemPlaceDecompositionGroup pl x⁻¹ := fun z => by
  have e : x.1 (x⁻¹.1 z) = z := x.1.apply_symm_apply z
  rw [← hx (x⁻¹.1 z), e]

lemma conj_mem {F L : Fld} (cm : CM F L) {s g : G} (hs : s ∈ Gal F) (hg : g ∈ Gal L) :
    s * g * s⁻¹ ∈ Gal L := by
  have le : Gal L ≤ Gal F := IntermediateField.fixingSubgroup_antitone cm.le
  by_cases h : s ∈ Gal L
  · exact (Gal L).mul_mem ((Gal L).mul_mem h hg) ((Gal L).inv_mem h)
  · have h1 : s * g ∉ Gal L := fun e => h (by simpa using (Gal L).mul_mem e ((Gal L).inv_mem hg))
    have h2 : s⁻¹ ∉ Gal L := fun e => h (by simpa using (Gal L).inv_mem e)
    exact cm.two _ ((Gal F).mul_mem hs (le hg)) _ ((Gal F).inv_mem hs) h1 h2
end J

theorem targetRepModL_holds : TargetRepModL := by
  intro N n q _ L S c R om A p0 hN hc cm tf
  have h0 : (0 : Qb) ^ N ≠ c := by
    rw [zero_pow hN.ne']; exact hc.symm
  obtain ⟨hhom, hsm, X, hX⟩ := tf.spc 0 p0 L h0 cm.fd le_rfl (zero_mem L)
  have lift : ∀ h : FunctionFieldGaloisGroup (kp L), ∃ h', MemPlaceDecompositionGroup p0 h' ∧ S.σ h' = S.σ h := fun h =>
    S.lift 0 p0 (S.σ h) (S.mem h) (map_zero _)
  choose s0 hs0 hs0σ using lift
  have Thom : IsHom (Gal L) (fun τ => X * red (R c 0) τ * X⁻¹) := fun a ha b hb => by
    simp only [hhom a ha b hb]; group
  have kerAd : ∀ k, MemPlaceDecompositionGroup p0 k → S.σ k = 1 → A.Ad k = 1 := fun k hk hσ => by
    have hm : S.σ k ∈ Gal L := hσ ▸ (Gal L).one_mem
    have e1 : A.ρ k = 1 := by
      rw [hX k hk hm, hσ, hhom.one]; simp
    refine Equiv.ext fun M => ?_
    rw [A.adi k hm, e1]
    simp [C.inn]
  have eqAd : ∀ x y, MemPlaceDecompositionGroup p0 x → MemPlaceDecompositionGroup p0 y → S.σ x = S.σ y → A.Ad x = A.Ad y := fun x y hx hy e => by
    have := kerAd (x⁻¹ * y) (J.MemPlaceDecompositionGroup₂.mul (J.MemPlaceDecompositionGroup₂.inv hx) hy) (by simp [e])
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this
  have hσ3 : ∀ s g, S.σ (s0 s * s0 g * (s0 s)⁻¹) = S.σ (s * g * s⁻¹) := fun s g => by
    simp only [map_mul, map_inv, hs0σ]
  refine ⟨⟨fun h => X * red (R c 0) (S.σ h) * X⁻¹, fun h => om (S.σ h), fun h => A.J (s0 h),
    ⟨⟨fun h => A.Ad (s0 h), ?_⟩, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, X, ⟨?_, ?_, Thom, ?_⟩, ?_, ?_⟩
  · exact kerAd _ (hs0 1) (by rw [hs0σ, map_one])
  · intro x y
    show A.Ad (s0 (x * y)) = A.Ad (s0 x) * A.Ad (s0 y)
    rw [← map_mul]
    exact eqAd _ _ (hs0 _) (J.MemPlaceDecompositionGroup₂.mul (hs0 _) (hs0 _)) (by simp only [map_mul, hs0σ])
  · intro x y hx hy
    show X * red (R c 0) (S.σ (x * y)) * X⁻¹ = _
    rw [map_mul]
    exact Thom _ hx _ hy
  · intro x y _ _
    simp only [map_mul]
  · intro s g _
    simp only [map_mul, map_inv]
    rw [mul_comm (om (S.σ s)), mul_assoc, mul_inv_cancel, mul_one]
  · intro s g hs hg
    have hs' : S.σ (s0 s) ∉ Gal L := by rwa [hs0σ]
    have hg' : S.σ (s0 g) ∈ Gal L := by rwa [hs0σ]
    have hc3 : S.σ (s * g * s⁻¹) ∈ Gal L := by
      simpa only [map_mul, map_inv] using J.conj_mem cm (S.mem s) hg
    have e := A.pol (s0 s) (s0 g) hs' hg'
    rw [hX _ (J.MemPlaceDecompositionGroup₂.mul (J.MemPlaceDecompositionGroup₂.mul (hs0 s) (hs0 g)) (J.MemPlaceDecompositionGroup₂.inv (hs0 s))) (by rwa [hσ3]), hσ3,
      hX _ (hs0 g) hg', hs0σ, tf.lamD 0 p0 h0 _ (hs0 g) hg', hs0σ] at e
    exact e
  · intro h hh
    show ⇑(A.Ad (s0 h)) = _
    rw [A.adi _ (by rwa [hs0σ]), hX _ (hs0 h) (by rwa [hs0σ]), hs0σ]
  · intro h hh
    exact A.adjoint_eq_outer _ (by rwa [hs0σ])
  · intro h _; rfl
  · intro h _; rfl
  · exact ⟨(hsm.choose), hsm.choose_spec.1, fun g hg hN' => by
      simp [hsm.choose_spec.2 g hg hN']⟩
  · exact fun h hh hm => hX h hh hm
  · intro h h' hh' e
    exact eqAd _ _ (hs0 h) hh' (by rw [hs0σ, e])

end DworkFamily.R
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace A
variable {F : Fld} (S : Sg F)

theorem constEmbedding_cancel {x y : Qb} (h : kc x = kc y) : x = y := MoretBaillyTheory.SimpleRootsOfFibre.cH_injective x y h

theorem decOn_iff {a : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a) (g : FunctionFieldGaloisGroup F) (τ : G) :
    MoretBaillyTheory.DecOn p g.1 Set.univ τ ↔ MemPlaceDecompositionGroup p g ∧ S.σ g = τ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, AlgEquiv.ext fun x => constEmbedding_cancel ?_⟩
    rw [← S.act]
    exact h2 x trivial
  · rintro ⟨h1, rfl⟩
    exact ⟨h1, fun c _ => S.act g c⟩

theorem decOn_id {a : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a) (g : FunctionFieldGaloisGroup F) (h : MoretBaillyTheory.DecOn p g.1 Set.univ id) : MemPlaceDecompositionGroup p g ∧ S.σ g = 1 :=
  (decOn_iff S p g 1).1 h

theorem decOn_N {a : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a) (g : FunctionFieldGaloisGroup F) (N : Fld) (h1 : MemPlaceDecompositionGroup p g) (h2 : S.σ g ∈ Gal N) :
    MoretBaillyTheory.DecOn p g.1 N id := ⟨h1, fun c hc => by
  have h3 : S.σ g c = c := (IntermediateField.mem_fixingSubgroup_iff _ _).1 h2 c hc
  have h4 := S.act g c
  rw [h3] at h4
  exact h4⟩

theorem poly (g : FunctionFieldGaloisGroup F) (q : Qb[X]) :
    g.1 (algebraMap Qb[X] Kb q) = algebraMap Qb[X] Kb (q.map (S.σ g : Qb →+* Qb)) := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, Polynomial.map_add, ha, hb]
  | monomial n a =>
    have h := S.act g a
    unfold kc at h
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, MoretBaillyTheory.SimpleRootsOfFibre.ar_apply_X, h]
    simp

theorem img (hI : PlaceImageStatement) (g : FunctionFieldGaloisGroup F) (a : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ a) :
    ∃ p' : MoretBaillyTheory.PlaceOverPoint₂ (S.σ g a), ∀ z, g.1 z ∈ p'.O ↔ z ∈ p.O := by
  refine hI g.1 (S.σ g).toRingEquiv a _ p fun q => ⟨q.map ((S.σ g).symm : Qb →+* Qb), ?_, ?_⟩
  · rw [poly S, Polynomial.map_map]
    congr 1
    ext n
    simp
  · have h := Polynomial.eval_map_apply (p := q.map ((S.σ g).symm : Qb →+* Qb)) (S.σ g : Qb →+* Qb) a
    rw [Polynomial.map_map] at h
    have e : q.map ((S.σ g : Qb →+* Qb).comp ((S.σ g).symm : Qb →+* Qb)) = q := by
      ext n
      simp
    rw [e] at h
    exact h.symm

theorem fontaineMazurStatement_conj {a a' : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a) (p' : MoretBaillyTheory.PlaceOverPoint₂ a') (u g : FunctionFieldGaloisGroup F) (h : ∀ z, u.1 z ∈ p'.O ↔ z ∈ p.O)
    (hg : MemPlaceDecompositionGroup p g) : MemPlaceDecompositionGroup p' (u * g * u⁻¹) := fun z => by
  obtain ⟨y, rfl⟩ := u.1.surjective z
  have e : (u * g * u⁻¹).1 (u.1 y) = u.1 (g.1 y) := by
    show u.1 (g.1 (u.1.symm (u.1 y))) = _
    rw [RingEquiv.symm_apply_apply]
  rw [e, h, h, hg]

theorem mv_inv {a a' : Qb} (p : MoretBaillyTheory.PlaceOverPoint₂ a) (p' : MoretBaillyTheory.PlaceOverPoint₂ a') (u : FunctionFieldGaloisGroup F) (h : ∀ z, u.1 z ∈ p'.O ↔ z ∈ p.O) (z : Kb) :
    (u⁻¹).1 z ∈ p.O ↔ z ∈ p'.O := by
  rw [← h]
  have e : u.1 ((u⁻¹).1 z) = z := u.1.apply_symm_apply z
  rw [e]

variable {Q : Type} [Group Q] (Ad B : FunctionFieldGaloisGroup F →* Q)

abbrev XX : Type := {x : Q // ∃ k, S.σ k = 1 ∧ x = Ad k}

variable (hk : ∀ h, ∃ k, S.σ k = 1 ∧ Ad h = Ad k * B h)

include hk in
theorem stay (h : FunctionFieldGaloisGroup F) (x : XX S Ad) : ∃ k, S.σ k = 1 ∧ Ad h * x.1 * (B h)⁻¹ = Ad k := by
  obtain ⟨k, h1, h2⟩ := x.2
  obtain ⟨k', h3, h4⟩ := hk h
  refine ⟨h * k * h⁻¹ * k', by simp [h1, h3], ?_⟩
  have h5 : Ad k' = Ad h * (B h)⁻¹ := by rw [h4]; simp
  rw [h2, map_mul, map_mul, map_mul, map_inv, h5]
  group

@[reducible] def ma : MulAction (FunctionFieldGaloisGroup F) (XX S Ad) where
  smul h x := ⟨Ad h * x.1 * (B h)⁻¹, stay S Ad B hk h x⟩
  one_smul x := Subtype.ext (by
    show Ad 1 * x.1 * (B 1)⁻¹ = x.1
    simp)
  mul_smul g h x := Subtype.ext (by
    show Ad (g * h) * x.1 * (B (g * h))⁻¹ = Ad g * (Ad h * x.1 * (B h)⁻¹) * (B g)⁻¹
    rw [map_mul, map_mul]
    group)

def ac : FunctionFieldGaloisGroup F →* Equiv.Perm (XX S Ad) := @MulAction.toPermHom _ _ _ (ma S Ad B hk)

theorem ac_val (h : FunctionFieldGaloisGroup F) (x : XX S Ad) : (ac S Ad B hk h x).1 = Ad h * x.1 * (B h)⁻¹ := rfl

theorem fin (K : Subgroup (FunctionFieldGaloisGroup F)) [K.Normal] [Finite (FunctionFieldGaloisGroup F ⧸ K)] (hK : ∀ h ∈ K, Ad h = 1) : Finite (XX S Ad) := by
  let f := QuotientGroup.lift K Ad (fun h hh => hK h hh)
  have h1 : (Set.range f).Finite := Set.finite_range f
  have h2 : {x : Q | ∃ k, S.σ k = 1 ∧ x = Ad k}.Finite := h1.subset (by
    rintro x ⟨k, -, rfl⟩
    exact ⟨QuotientGroup.mk k, rfl⟩)
  exact h2.to_subtype
end A
open A

end DworkFamily.R
end
end
