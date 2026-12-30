module
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.AuxiliaryPolynomial
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.RationalSystems

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.StateDescentLemmas
open AbcNumberFields AbcNumberFields.SharpDiscriminant.Core MvPolynomial NumberField IsDedekindDomain

def l1Norm {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def Small (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ l1Norm P ≤ X ^ b

def SmallPoly (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, Small X b (q.coeff k)

def ModelSmall (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : Model Empty s Φ B) : Prop :=
  Small X b 𝓜.dl ∧ SmallPoly X b 𝓜.W ∧ (∀ f, SmallPoly X b (𝓜.el f) ∧ SmallPoly X b (𝓜.mp f)) ∧ ∀ β, Small X b (𝓜.P β)

section Symbols
variable {L : Type} [Field L]

def cuspCoord : Fin 3 → L → L := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]

def cuspDeriv : Fin 3 → L → L := ![fun _ => 1, fun _ => -1, fun x => -(x ^ 2)⁻¹]

structure Symbol (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  coord : Fin 3
  start : Fin d
  frequency₅ : Fin d.factorial
  shift : Bool
deriving DecidableEq, Fintype

variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)

def Symbol.Legal (b : Symbol d) : Prop := b.shift = true → (b.frequency₅ : ℕ) = 0

def Symbol.base (b : Symbol d) : L :=
  (∑ j ∈ Finset.range d.factorial, ζ ^ (j * (b.frequency₅ : ℕ)) * cuspCoord b.coord (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def Symbol.val (b : Symbol d) : L := b.base ζ x ^ d.factorial

def Symbol.grad (b : Symbol d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.frequency₅ : ℕ)) * cuspDeriv b.coord (x ((b.perm ^ j) b.start))) • g ((b.perm ^ j) b.start)

def jacobian (H : Fin s → Symbol d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).base ζ x) • (H a).grad ζ x g).det

structure Generic : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  base_ne : ∀ b : Symbol d, b.grad ζ x g ≠ 0 → b.base ζ x ≠ 0

end Symbols

section Places
variable {L : Type} [Field L] [NumberField L]

def cuspWeight (v : L → ℝ) (y : L) : ℝ := max (v y) 0 + max (v (1 - y)) 0 - max (-v y) 0

end Places

abbrev Frame (d s : ℕ) := Fin s → Option (Symbol d)

abbrev SymbolIndex (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ Symbol d ⊕ Symbol d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure ModelAt {s : ℕ} {Φ B : Type} (𝓜 : Model Empty s Φ B) (b : ℕ) (t : Fin s → ℚ) (L : Type) [Field L]
    [NumberField L] (ϑ : L) : Prop where
  holds : 𝓜.Holds Empty.elim
  ne : evB Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (evB Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (evB Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (evB Empty.elim fun i => (t i : L))).Splits
  root : evP Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def FramesWith (d : ℕ) (kap : ℕ → ℕ) (thr : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : Model Empty s (SymbolIndex d s S) S) (X b m : ℕ) (J : ℝ) (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → FinitePrime₂ L) (β : Nat.Primes → S)
    (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → ModelSmall X b 𝓜 → thr b m * Real.log X ≤ J → ModelAt 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i, Unr (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (normalisedOrderAt (w q) q (𝓜.val Empty.elim t ϑ (𝓜.ph (β q))) -
        𝓜.eps Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.ph βi))‖ →
    Rel (kap b) m J t

def charCoeff {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def HasRelation (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ Small X κ H ∧ aeval t H = 0

structure State (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧ ∀ i j, (right i j).natAbs ≤ X ^ b
  scale : ℤ
  scale_spec : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  eqn_spec : ∀ i, (eqn i).Monic ∧ SmallPoly X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def State.coords {X b s r d : ℕ} {a : Fin d → ℚ} (S : State X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

def StateDescent (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : State X b (s + 1) r a), s + 1 + r = d → 2 ≤ X → d ≤ b →
    HasRelation X b S.coords → Nonempty (State X (G b) s (r + 1) a)

def StateZero (G : ℕ → ℕ) : Prop :=
  ∀ (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F), Module.finrank ℚ F = d → 2 ≤ X → d ≤ b →
    State X b 0 d (charCoeff d x₀) → AbcVojtaHyperbolicity.ht x₀ < G b * Real.log X

def StateMono : Prop :=
  (∀ (X X' b b' s r d : ℕ) (a : Fin d → ℚ) (S : State X b s r a), 2 ≤ X → X ≤ X' → b ≤ b' →
    ∃ S' : State X' b' s r a, S'.coords = S.coords) ∧
  ∀ (X X' κ κ' s : ℕ) (t : Fin s → ℚ), 2 ≤ X → X ≤ X' → κ ≤ κ' → HasRelation X κ t → HasRelation X' κ' t

end AbcNumberFields.SharpDiscriminant.StateDescentLemmas
