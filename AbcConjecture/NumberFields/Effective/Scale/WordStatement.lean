import AbcConjecture.NumberFields.Effective.Scale.AuxiliaryLatticeStatement
import AbcConjecture.NumberFields.Effective.RulesAtOnePrime.LengthDefs

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

def ShapedMove : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (S : Lev d n) {dep : ι → ℕ}
  (F : BlockVariableName dep → IVar) (z : ι → ℤ) (g : GG) (y : A.M.F) (e p p' m : ℝ), (∀ α, Loc (F α)) → Off (mvF g F) (G.fr dep z F) p' →
  Spread.Shaped S F y e (p + p') m → Spread.Shaped S F (g⁻¹ • y) e p m
def TightLevel : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ (w : BlockVariableName dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.IsEffectiveStandardRep a.F w x (K.er 60) 100 1 →
  nrm x.ctr ≤ K.Q * K.lam → TwistedHeight₂ d a.q a.Λ x ≤ 2 * K.er 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.er 4 ∧ -(K.er 4 * K.J) ≤ Phi d a.q a.Λ (x.step l)
def WordShaped : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, ∀ x : LatticeWord (G.Atom dep (ι → ℤ)), x.All a.IsAdmissibleAtomAuxPrime → wordSize₂ x ≤ K.Q →
  A.Word (x.eval V.val) ∧ -d.deg (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    Spread.Shaped K.S a.F ((N : ℝ≥0) • Fil.ind (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def Corner : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, ∀ t : Blk dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.er 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0

section
variable {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : Anchor K dep τ} (V : a.Vals)
def TightAt : Prop := ∀ z (x : G.Atom dep (ι → ℤ)), a.Adm z → a.IsAdmissibleAtomAuxPrime x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ SmallN K a.q a.Mx x.y) → -(K.er 2 * K.J) ≤ a.Ψ z (V.val x)
def ConAt : Prop := ∀ (z : ι → ℤ) (l : ι) (u : ℕ) (g b : ℝ) (s : Blk dep → ℝ≥0), a.Adm z → dep l = 1 → 0 < z l → (u : ℤ) ∣ z l →
  0 ≤ g → g ≤ K.Q → (∀ β, s β = if G.Blk.l β = l then 1 else 0) →
  Steps.lenAt A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.er 2 * K.J
def EffectiveLiouvilleIndexBound : Prop := ∀ (z : ι → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : LatticeWord (G.Atom dep (ι → ℤ))), a.Adm z → a.HasNearlyFixedCutPoint ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.All a.IsAdmissibleAtomAuxPrime → x'.All a.IsAdmissibleAtomAuxPrime → wordSize₂ x + wordSize₂ x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.Blk.l β), γ⟩ ≤ x'.eval V.val →
  iotaOff A a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * ValLat.rel (x.eval V.val) (x'.eval V.val) -
    a.Ψ z (x.eval V.val) - a.Ψ 0 (x'.eval V.val) + K.er 2 * K.J
def RedAt : Prop := ∀ (𝒲 : List (LatticeWord (G.Atom dep (ι → ℤ)))) (M : ℤ), (∀ x ∈ 𝒲, x.All a.IsAdmissibleAtomAuxPrime) → (𝒲.map wordSize₂).sum ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ P ∈ K.S.W, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
    ∃ E : BlockVariableName dep → NameSampleSpace → ZMod ((P : ℕ) ^ n), Unif (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |ValLat.val (x.eval V.val) -
      ValLat.val (x.eval fun i => a.stp i.y i.s i.t (i.β * K.sig) P E)| ≤ wordSize₂ x * (6 / (K.Q : ℝ) ^ 4)
end

def AtomTight : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, TightAt V
def Congruence : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Std → Shape K dep τ → ∀ V : a.Vals, ConAt V
def Liouville : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, EffectiveLiouvilleIndexBound V
def Reduction : Prop := ∀ {A : Arith} {d : Degree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, RedAt V

def numer {ι V : Type} (q : ℕ) (Mx : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) : ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (Mx l - e v l)
def TemplateShape : Prop := ∀ {A : Arith} {d : Degree A} (T : Template) (K : Ctx d T.n) (s : WittJets.Scale) (m : ℕ),
  MachineQ.Hyp T s m → K.Q = 100 * m ^ 3 → Shape K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
    ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q
def Numerators : Prop := ∀ {A : Arith} {d : Degree A} (T : Template) {K : Ctx d T.n} (a : Anchor K T.dep T.τ) (Q' : ℕ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.Nums → K.Q ^ 12 ≤ Q' → ValQ T Q' K.J a.q y e →
  (∀ v l, e v l ≤ a.Mx l) ∧ (∀ v, a.Adm (numer a.q a.Mx y e v)) ∧ numer a.q a.Mx y e T.o = 0 ∧
    ∀ v ∈ T.small, SmallN K a.q a.Mx (numer a.q a.Mx y e v)
end AbcNumberFields.E.Scale
