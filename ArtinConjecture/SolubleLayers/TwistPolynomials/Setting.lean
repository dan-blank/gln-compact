import ArtinConjecture.SolubleLayers.TwistPolynomials.Hypotheses
import ArtinConjecture.SolubleLayers.TwistPolynomials.FieldOfValues
import ArtinConjecture.SolubleLayers.TwistPolynomials.Defs
noncomputable section
namespace ArtinSoluble.G
open R Iwasawa
variable {p : ℕ} [Fact p.Prime] (D : Setting p) {ι ι' σ : Type}

def IsLayer (L : LimitField p) : Prop := L = D.K ∨ ∃ B : D.Layer, B.Safe ∧ L = B.U

structure Step (L L' : LimitField p) : Prop where
  lower : IsFld D L
  upper : IsFld D L'
  galois : IsGaloisExt L.toSubgroup L'
  degree : (L = D.K ∧ L' = D.Kω) ∨ L'.toSubgroup.relIndex L = p
  unram : ∀ w, Inert D L w → w.Unram L L'

def Bdd (F : Set (Place p)) : Prop := (Place.char '' F).Finite

def New (F : Set (Place p)) (w : Place p) : Prop := ∀ v ∈ F, v.char ≠ w.char

structure IsCStablePrimeSet (L : LimitField p) (W : Set (Place p)) : Prop extends IsPrimeSet L.toSubgroup W where
  cStable : D.CStable W

structure Line (w : Place p) : Prop where
  deep : w.IsDeep D.K
  notMem : w ∉ D.R
  kind : (∃ q : D.Probe, w ∈ q.w.prime D.K) ∨ D.Good w ∧ ∃ φ, w.IsFrob D.K φ ∧
    (φ ∈ D.K1 ∧ Function.Injective (D.ξ · φ) ∨ D.ω φ = -1 ∧ ∃ j, ∀ k, D.ξ k (φ * φ) = D.ξ j (φ * φ) → k = j)

def Distinct (L : LimitField p) (w : ι → Place p) : Prop := ∀ i j, w j ∈ (w i).prime L → i = j

structure Lines (L : LimitField p) (w : ι → Place p) (c : ι → ι) : Prop where
  line : ∀ i, Line D (w i)
  unram : ∀ i, (w i).I ≤ L
  distinct : Distinct L w
  conj : ∀ i, D.c • w i ∈ (w (c i)).prime L

structure Over (L L' : LimitField p) (w : ι → Place p) (w' : ι' → Place p) (π : ι' → ι) : Prop where
  lower : Distinct L w
  upper : Distinct L' w'
  mem : ∀ a, w' a ∈ (w (π a)).prime L
  surj : ∀ i, ∀ v ∈ (w i).prime L, ∃ a, v ∈ (w' a).prime L'

variable {D}

structure Frame (X : Slice D) (V : Values X.toSliceRing) where
  τ : Place p → 𝔾 p
  φ : Place p → 𝔾 p
  root : Place p → V.Oˣ
  isDeep : ∀ {w}, Line D w → Marked.IsDeep ⟨w, τ w, φ w⟩ D.K
  tame_τ : ∀ {w}, Line D w → PadicInt.toZMod (w.tame (τ w)) = 1
  τ_smul : ∀ {w}, Line D w → ∀ g ∈ D.K, τ (g • w) = g * τ w * g⁻¹
  τ_c : ∀ {w}, Line D w → τ (D.c • w) = D.c * (τ w)⁻¹ * D.c⁻¹
  φ_smul : ∀ {w}, Line D w → ∀ g ∈ D.Kc, φ (g • w) = g * φ w * g⁻¹
  frob_testPrime : ∀ q : D.Probe, φ q.w = q.φ
  root_oneUnit : ∀ {w}, Line D w → V.OneUnit (root w)
  root_spec : ∀ {w}, Line D w → ∃ α : ZMod p → V.O, (X.H w).map (algebraMap X.Λ V.O) = ∏ i, (1 - .C (α i) * .X) ∧
    α 0 = root w ∧ ∀ i, V.red (α i) ^ 2 = V.red (α 0) ^ 2 → i = 0
  root_smul : ∀ {w}, Line D w → ∀ g ∈ D.K, root (g • w) = root w
  root_c : ∀ {w}, Line D w → root (D.c • w) = (root w)⁻¹
  root_testPrime : ∀ q : D.Probe, root q.w = 1
  root_congr : ∀ {w v}, Line D w → Line D v →
    (X.H w).map (Ideal.Quotient.mk X.𝔓) = (X.H v).map (Ideal.Quotient.mk X.𝔓) → V.red (root w) = V.red (root v)
  ζ : V.Oˣ
  ζ_prim : IsPrimitiveRoot ζ p
  cyc : 𝔾 p → V.Oˣ
  cyc_mul : ∀ g ∈ D.K, ∀ h ∈ D.K, cyc (g * h) = cyc g * cyc h
  cyc_pow : cyc ^ p = 1
  cyc_ker : ∃ k : ℕ, ∀ g ∈ D.K, (p : ℤ_[p]) ^ k ∣ eps p g - 1 ∧ (cyc g = 1 ↔ (p : ℤ_[p]) ^ (k + 1) ∣ eps p g - 1)
  cyc_surj : ∃ g ∈ D.K1, cyc g = ζ

variable (D) in
structure SliceWithHypotheses where
  X : Slice D
  I : Imports X

variable (D) in
structure Ctx extends SliceWithHypotheses D, toValues : Values X.toSliceRing, Frame X toValues

namespace Ctx
variable (C : Ctx D) (L L' : LimitField p)

abbrev UnitValuedFunctions : Type := 𝔾 p → C.Oˣ

def om : C.UnitValuedFunctions := fun g => Units.map (Int.castRingHom C.O).toMonoidHom (D.ω g)

structure IsPoint (b : Bool) (S : Set (Place p)) (χ : C.UnitValuedFunctions) (f : Iwasawa C.X.Λ (Cl L.toSubgroup S) →ₐ[C.X.Λ] C.O) : Prop where
  level : IsLevel L S
  R_subset : D.R ⊆ S
  branch : b = true → L = D.K
  small : ∃ R, C.Small R ∧ ∀ x, f x ∈ R
  eq : ∀ g ∈ L, f (of _ (cl L S g)) = (cond b (χ * C.om) χ) g

def IsChar (χ : C.UnitValuedFunctions) : Prop := ∃ S f, C.IsPoint L false S χ f

def IsChar' (χ : C.UnitValuedFunctions) : Prop := C.IsChar L χ ∨ L = D.K ∧ C.IsChar L (χ * C.om)

def IsFin (η : C.UnitValuedFunctions) : Prop := C.IsChar' L η ∧ ∃ k : ℕ, ∀ g ∈ L, η g ^ (2 * p ^ k) = 1

def Unr (χ : C.UnitValuedFunctions) (w : Place p) : Prop := ∀ g ∈ w.I, g ∈ L → χ g = 1

structure IsTwist (χ : C.UnitValuedFunctions) : Prop where
  isChar : C.IsChar L χ
  torus : ∃ S, IsLevel L S ∧ ∀ g ∈ L, IsOfFinOrder (cl L S g) → χ g = 1
  unr : ∀ w, Inert D L w → C.Unr L χ w

def Anti (χ : C.UnitValuedFunctions) : Prop := ∀ g ∈ L, χ (D.c * g * D.c⁻¹) = (χ g)⁻¹

def IsGood (χ : C.UnitValuedFunctions) : Prop := ∀ w ∉ pPlaces p, ¬ D.Good w → C.Unr L χ w

def xi (j : ZMod p) (g : 𝔾 p) : C.κ := C.bar (C.X.axis₀ (D.θ₀ (D.ξ j g)))

def Moves (χ : C.UnitValuedFunctions) (w : Place p) : Prop := ∃ g ∈ w.D, g ∈ L ∧ g ∈ D.K1 ∧ ∀ j, C.red (χ g) * C.xi j g ≠ 1

def MovesOn (χ : C.UnitValuedFunctions) : Prop := ∀ w ∉ D.pR, w.Unram L L' ∨ C.Moves L χ w

def Nondeg (χ : C.UnitValuedFunctions) : Prop := ∃ g ∈ L, g ∈ D.K1 ∧ eps p g = 1 ∧ ∏ j, C.red (χ g) * C.xi j g ≠ 1

structure Reg (χ : C.UnitValuedFunctions) : Prop where
  reached : Reached D L
  nondeg : C.Nondeg L χ
  unit : ∃ b S f, C.IsPoint L b S χ f ∧ ∀ e, IsUnit (f (C.I.Θ e b L S))

structure Dual [Fintype σ] (η : σ → C.UnitValuedFunctions) : Prop where
  lower : Reached D L
  upper : Reached D L'
  le : L' ≤ L
  degree : (L = D.K ∧ L' = D.Kω) ∨ ∃ k, L'.toSubgroup.relIndex L = p ^ k
  card : Fintype.card σ = L'.toSubgroup.relIndex L
  mul : ∀ s, ∀ g ∈ L, ∀ h ∈ L, η s (g * h) = η s g * η s h
  triv : ∀ s, ∀ g ∈ L', η s g = 1
  inj : ∀ s s', (∀ g ∈ L, η s g = η s' g) → s = s'

def mark (w : Place p) : Marked p := ⟨w, C.τ w, C.φ w ^ deg D.K L w⟩

structure Through (χ : C.UnitValuedFunctions) (w : Place p) : Prop where
  line : Line D w
  unram : w.I ≤ L
  unr : C.Unr L χ w
  eq : C.root w ^ deg D.K L w * χ (C.mark L w).φ = 1

def IsCoeff (e : Bool) (χ : C.UnitValuedFunctions) (J : Set (Place p)) (x : C.O) : Prop :=
  ∃ (hL : L ≤ D.K) (b : Bool) (S : Set (Place p)) (f : _) (n : ℕ) (w : Fin n → Place p) (Dn : Finset (Fin n) → C.O),
    C.IsPoint L b S χ f ∧ IsUnit (f (C.I.Θ e b L S)) ∧ IsReps L J w ∧ Disjoint S J ∧
    (C.I.sys e b L hL).IsKurihara S (fun i => C.mark L (w i)) f.toRingHom Dn ∧ Dn .univ = f (C.I.Θ e b L S) * x

def coef (χ : C.UnitValuedFunctions) (e : Bool) (J : Set (Place p)) : C.O := Classical.epsilon (C.IsCoeff L e χ (primesOf L J))

def A (χ : C.UnitValuedFunctions) (w : ι → Place p) (e : Bool) (J : Finset ι) : C.O := C.coef L χ e (w '' J)

def P {B : Type} [CommRing B] (j : C.O →+* B) (χ : C.UnitValuedFunctions) (w : ι → Place p) (e : Bool) (J : Finset ι) : B := j (C.A L χ w e J)

structure Passes (χ : C.UnitValuedFunctions) (w : ι → Place p) : Prop where
  twist : C.IsTwist L χ
  reg : C.Reg L χ
  through : ∀ i, C.Through L χ (w i)

structure Nice (χ : C.UnitValuedFunctions) (w : ι → Place p) : Prop extends C.Passes L χ w where
  good : C.IsGood L χ
  anti : C.Anti L χ

def Ample : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : ι → Place p) (c : ι → ι), Lines D L w c →
  (∀ i, (w i).Split D.K L) → ∃ χ, C.Nice L χ w ∧ Full c (rk D L) (C.P L C.red χ w).uncurry

structure Gauss {T : Type} [CommGroup T] [TopologicalSpace T] (R : Subalgebra C.X.Λ C.O) (θ : T → C.O) (j : Iwasawa R T →+* C.O) : Prop where
  base : C.Small R
  alg : ∀ r, j (algebraMap R _ r) = r
  eq : ∀ t, j (of R t) = θ t
  small : ∃ R', C.Small R' ∧ ∀ x, j x ∈ R'
  gauss : ∀ (I : Ideal C.O) x, j x ∈ I → mapCoeff T ((Ideal.Quotient.mk I).comp R.val.toRingHom) x = 0

end Ctx
end ArtinSoluble.G
