module

public import AbcConjecture.Foundations.WittJets.Definitions.Word

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.WittJets
open Heights

abbrev RelativeDimensionFunction := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ℝ →
  LatticeWord (Letter (Pt (ZMod (p ^ n)))) → LatticeWord (Letter (Pt (ZMod (p ^ n)))) → ℝ
abbrev ExactnessPredicate := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (n : ℕ), Comb W n → ℝ → Prop

def sig {A : Type} [CommRing A] (v : Fin 3) (e : ℕ) (z : Fin 3 → A) : Pt A :=
  ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v, ![z 0, z 1 ^ e * z 2, z 0] v, 0, 0, z 1, z 2, z 1]
structure Cst where
  n : ℕ
  r₀ : ℕ
  B : ℕ
  θ : ℝ
  g : ℕ → ℝ
  τa : ℝ≥0
  τb : ℝ≥0
  γ₁ : ℝ
  g₂ : ℝ
  γ₂ : ℝ
  ph : ℝ

namespace Cst
variable (c : Cst)
def wH : Fin 7 → ℝ≥0 := ![0, 0, 0, 0, 1, 1, 1]
def h {V : Type} : LatticeWord (Letter V) := .atom (.c wH c.θ)
end Cst

def RelLengthDimensionComparison (X : ExactnessPredicate) (D : RelativeDimensionFunction) : Prop :=
  ∀ (n : ℕ) {V : Type} (𝒲 : List (LatticeWord (Letter V) × LatticeWord (Letter V))) (η : ℝ), 0 < n →
    (∀ q ∈ 𝒲, q.1.All Letter.IsAdmissibleLetter ∧ q.2.All Letter.IsAdmissibleLetter) → 0 < η →
    ∃ (s : Scale) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (ζ : Comb W n) (σ : ℝ)
      (E : BlockName₂ n → NameSampleSpace → ZMod (p ^ n)) (y : V → Pt (ZMod (p ^ n))),
      X p W n ζ (σ ^ 2) → Unif (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      let val := fun x : LatticeWord (Atom (Pt (ZMod (p ^ n))) n) => x.eval (atP ζ E σ)
      let ℓ₀ := ValLat.rel (val (s.M n)) (val (s.O n))
      v₀ ≤ ℓ₀ ∧ ∀ q ∈ 𝒲,
        |ValLat.rel (val ((q.1.map (Letter.map y)).bind (s.S n))) (val ((q.2.map (Letter.map y)).bind (s.S n))) -
          ℓ₀ * D p n (s.N * σ) (q.1.map (Letter.map y)) (q.2.map (Letter.map y))| ≤ η * ℓ₀

def Adm (R : Regime) (τ : Fin 7 → ℝ≥0) (x : Pt IntegerSeq) : Prop :=
  ∀ l, R.Exp (x l) ∧ R.sz (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l

def res (i m : ℕ) (x : Pt IntegerSeq) : Pt (ZMod m) := fun l => (x l i : ZMod m)

structure LimitConfiguration (X : ExactnessPredicate) (R : Regime) (τ : Fin 7 → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : RkLat 𝔏]
  val : Atom (Pt IntegerSeq) R.n → 𝔏
  Tight : Pt IntegerSeq → Set 𝔏
  ix : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, Adm R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : Blk R.n → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  tight_val : ∀ x : Atom (Pt IntegerSeq) R.n, Adm R τ x.y → x.Pos → val x ∈ Tight x.y
  tight_sup : ∀ z, Adm R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  tight_inf : ∀ z, Adm R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  tight_const : ∀ y : Pt ℤ, Tight (fun l => (y l : IntegerSeq)) = Tight 0
  indexLe : ∀ u g S S', (LimitPlaceIndex.fin u).IsAdmissiblePlace R → 0 ≤ g → ix u g S S' ≤ (LimitPlaceIndex.fin u).depth R * g * ValLat.rel S S'
  indexTriangle : ∀ u g S S' S'', (LimitPlaceIndex.fin u).IsAdmissiblePlace R → 0 ≤ g → ix u g S S'' ≤ ix u g S S' + ix u g S' S''
  indexSup : ∀ u g z S', (LimitPlaceIndex.fin u).IsAdmissiblePlace R → 0 ≤ g → Adm R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ix u g (S₁ ⊔ S₂) S' ≤ ix u g S₁ S' + ix u g S₂ S'
  indexInf : ∀ u g z S, (LimitPlaceIndex.fin u).IsAdmissiblePlace R → 0 ≤ g → Adm R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ix u g S (S₁ ⊓ S₂) ≤ ix u g S S₁ + ix u g S S₂
  con : ∀ u g z s β, (LimitPlaceIndex.fin u).IsAdmissiblePlace R → 0 < (LimitPlaceIndex.fin u).depth R → 2 * (LimitPlaceIndex.fin u).depth R < τ 6 → 0 ≤ g → Adm R τ z →
    z 6 = cst u → (∀ b, s b = if Blk.l b = 6 then 1 else 0) → ix u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  depth_mul_rel_le : ∀ {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) z (ω : Fin 7 → ℝ≥0) (γ : ℝ) S K,
    (∀ f, (LimitPlaceIndex.fin (u f)).IsAdmissiblePlace R ∧ 0 ≤ g f) → Pairwise (fun f f' => (LimitPlaceIndex.fin (u f)).Disj R (.fin (u f'))) →
    Adm R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z → K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω β.l, 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω β.l, γ⟩ ≤ K →
    (∑ f, (LimitPlaceIndex.fin (u f)).depth R * g f - γ) * ValLat.rel S K ≤ ∑ f, ix (u f) (g f) S K
  W : ∀ P : Nat.Primes, JetTheory.ResData P
  ζ : ∀ p : ℕ × Nat.Primes, Comb (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, BlockName₂ R.n → NameSampleSpace → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.mostP, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ Unif fun ω α => E p α ω
  big : Tendsto σ R.mostP atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.mostP, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : LatticeWord (Atom (Pt IntegerSeq) R.n), x.All (fun a => Adm R τ a.y ∧ a.Pos) →
    x'.All (fun a => Adm R τ a.y ∧ a.Pos) →
    Tendsto (fun p : ℕ × Nat.Primes => ValLat.rel ((x.map (Atom.map (res p.1 _))).eval (atP (ζ p) (E p) (σ p)))
      ((x'.map (Atom.map (res p.1 _))).eval (atP (ζ p) (E p) (σ p)))) R.mostP (𝓝 (ValLat.rel (x.eval val) (x'.eval val)))

attribute [instance] LimitConfiguration.rk

def LiouvilleLimitExists (X : ExactnessPredicate) : Prop :=
  ∀ (R : Regime) (τ : Fin 7 → ℝ≥0), 0 < R.n → (∀ l, 0 < τ l ∧ τ l < 2 ∧ ∃ q : ℚ, (τ l : ℝ) = q) → Nonempty (LimitConfiguration X R τ)

end AbcFoundations.WittJets
