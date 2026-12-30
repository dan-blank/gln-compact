import AbcConjecture.NumberFields.AllDegrees.SingleScale.BasePointStatement
import AbcConjecture.NumberFields.AllDegrees.SlopeLawStatements

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF HatAt)
open AbcNumberFields.E.Scale (app shA Sep)
open AbcNumberFields.E.Scale (AdmissibleWeights)
open AbcNumberFields.G (Blk BlockVariableName)
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

def TrackWords : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → FamilySubobject K dep) (ϱ : ℝ) (c : ℕ) (x : LatticeWord α),
    x.All (fun i => a.WordReducesWithinAtScale (f i) (U i) ϱ c) → wordSize₂ x * (c + 1) ≤ K.Q ^ 9 →
    a.WordReducesWithinAtScale (x.eval f) (fun P E => x.eval fun i => U i P E) (wordSize₂ x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (wordSize₂ x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : FamilySubobject K dep) (ϱ ϱ' : ℝ) (c c' : ℕ), a.WordReducesWithinAtScale T U ϱ c → a.WordReducesWithinAtScale T' U ϱ' c' → c + c' ≤ K.Q ^ 9 →
    ValLat.d1 T T' ≤ 2 * (ϱ + ϱ' + 1 / (K.Q : ℝ) ^ 60)
def WordShaped : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, ∀ x : LatticeWord (G.Atom dep (ι → K.C → ℤ)), x.All a.IsAdmissibleAtomAtScale → wordSize₂ x ≤ K.Q →
  A.Word (x.eval V.val) ∧ -A.deg (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    K.S.Shaped a.F ((N : ℝ≥0) • Fil.ind (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
section
variable {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : Anchor K dep τ} (V : a.Vals)
def TopAt : Prop := ∀ z (x : LatticeWord (G.Atom dep (ι → K.C → ℤ))), a.Adm z → x.All a.IsAdmissibleAtomAtScale → wordSize₂ x ≤ K.Q → a.Ψ z (x.eval V.val) ≤ K.er 2 * K.J
def TightAt : Prop := ∀ z (x : G.Atom dep (ι → K.C → ℤ)), a.Adm z → a.IsAdmissibleAtomAtScale x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ SmallN K a.q a.Mx x.y) → -(K.er 2 * K.J) ≤ a.Ψ z (V.val x)
def ConAt : Prop := ∀ (z : ι → K.C → ℤ) (l : ι) (u : A.O) (G : ℕ) (g b : ℝ) (s : Blk dep → ℝ≥0), a.Adm z → dep l = 1 →
  K.val (z l) ≠ 0 → u ∣ K.val (z l) → logNorm (u ^ G) = G * logNorm u → g ≤ K.Q → G ≤ g * K.sig → g * K.sig ≤ G + 1 →
  (∀ β, s β = if AbcNumberFields.G.Blk.l β = l then 1 else 0) →
  A.B.lenOff a.q (u ^ G) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.er 2 * K.J
def LiouvilleCutIndexBound : Prop := ∀ (z : ι → K.C → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : LatticeWord (G.Atom dep (ι → K.C → ℤ))), a.Adm z → a.ExistsNearlyFixedRayPoint ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.All a.IsAdmissibleAtomAtScale → x'.All a.IsAdmissibleAtomAtScale → wordSize₂ x + wordSize₂ x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.Blk.l β), γ⟩ ≤ x'.eval V.val →
  A.B.iotaOff a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * ValLat.rel (x.eval V.val) (x'.eval V.val) -
    a.Ψ z (x.eval V.val) - a.Ψ 0 (x'.eval V.val) + K.er 2 * K.J
def RedAt : Prop := ∀ (𝒲 : List (LatticeWord (G.Atom dep (ι → K.C → ℤ)))) (M : A.O), (∀ x ∈ 𝒲, x.All a.IsAdmissibleAtomAtScale) → (𝒲.map wordSize₂).sum ≤ K.Q → M ≠ 0 →
  logNorm M ≤ K.Q * K.J → ∀ M' : A.O, M' ≠ 0 → lh M' ≤ K.J → ∃ P ∈ K.S.W, P.1 ≠ a.q ∧ IsUnit (P.2 M) ∧ IsUnit (P.2 M') ∧
    ∃ E : Hat A n P (BlockVariableName dep × K.C), Unif (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |ValLat.val (x.eval V.val) -
      ValLat.val (x.eval fun i => stp K i.y i.s i.t (i.β * K.sig) P E)| ≤ wordSize₂ x * (6 / (K.Q : ℝ) ^ 4)
end

def WordTop : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, TopAt V
def Congruence : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, ConAt V
def Liouville : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, LiouvilleCutIndexBound V
def Reduction : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : Ctx A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : Anchor K dep τ), K.Nums → Shape K dep τ → ∀ V : a.Vals, RedAt V

def TemplateShape : Prop := ∀ {A : Host} (T : Template) (K : Ctx A T.n) (s : WittJets.Scale) (m : ℕ),
  E.MachineQ.Hyp T s m → K.Q = 100 * m ^ 3 → Shape K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧ Fintype.card T.ι ≤ K.Q ∧
    (∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) ∧
    ∃ occ : List T.V, occ.length ≤ K.Q ∧ (∀ r ∈ T.rules, r.z ∈ occ) ∧
      ∀ x ∈ E.MachineQ.words T s, x.All fun i => i.y.1 ∈ occ
structure Coefs {A : Host} {T : Template} {K : Ctx A T.n} (a : Anchor K T.dep T.τ) (occ : List T.V) (y : T.V → T.ι → A.O)
    (e : T.V → T.ι → ℕ) (m₀ : A.O) (c : T.V → T.ι → K.C → ℤ) : Prop where
  ne : m₀ ≠ 0 ∧ lh m₀ ≤ K.J
  le : ∀ v l, e v l ≤ a.Mx l
  adm : ∀ v, a.Adm (c v)
  zero : ∀ v l, y v l = 0 → c v l = 0
  small : ∀ v ∈ T.small, SmallN K a.q a.Mx (c v)
  val : ∀ v ∈ occ, ∀ l, K.val (c v l) = m₀ * ((a.q : ℕ) : A.O) ^ (a.Mx l - e v l) * y v l
def Numerators : Prop := ∀ {A : Host} (T : Template) {K : Ctx A T.n} (a : Anchor K T.dep T.τ) (Q' : ℕ) (M : A.O)
  (occ : List T.V) (y : T.V → T.ι → A.O) (e : T.V → T.ι → ℕ), K.Std → K.Q ^ 13 ≤ Q' → occ.length ≤ K.Q →
  Fintype.card T.ι ≤ K.Q → ValuesAdic T Q' K.J a.q M y e → ∃ m₀ c, Coefs a occ y e m₀ c
def NormalisedTemplateSlopeLaws : Prop := ∀ {A : Host} (T : Template) {K : Ctx A T.n} (a : Anchor K T.dep T.τ) (V : a.Vals)
  (s : WittJets.Scale) (m Q' : ℕ) (M m₀ : A.O) (occ : List T.V) (y : T.V → T.ι → A.O) (e : T.V → T.ι → ℕ)
  (c : T.V → T.ι → K.C → ℤ), K.Nums → E.MachineQ.Hyp T s m → OnePlace T → K.Q = 100 * m ^ 3 → M ≠ 0 → Shallow K a.q M →
  ValuesAdic T Q' K.J a.q M y e → (∀ r ∈ T.rules, r.z ∈ occ ∧ a.ExistsNearlyFixedRayPoint r.ω) → Coefs a occ y e m₀ c → TopAt V → TightAt V →
  ConAt V → LiouvilleCutIndexBound V → ∃ L : E.MachineQ.WordSlopeLaws T s m (fun v l => logNorm (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : LatticeWord (E.MachineQ.At T), ValLat.val (x.eval L.val) =
      ValLat.val ((x.map (G.Atom.map fun v : E.MachineQ.PointWithRole T => c v.1)).eval V.val)
def FrameFacts : Prop := ∀ {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : Ctx A n) (dep : ι → ℕ) (P : A.FieldPair)
  (E : Hat A n P (BlockVariableName dep × K.C)) (u : ι → Witt P.1), P ∈ K.S.W → Unif (fun ω α => E α ω) → (∀ l, IsUnit (u l)) →
  ∃ w : BlockVariableName dep → BlockVariableName dep × K.C → Witt P.1, IsFrame (Matrix.of w) ∧ ∀ (z : ι → K.C → ℤ) (y : ι → Witt P.1) s t b,
    (∀ l, u l * y l = P.2 (K.val (z l))) → atomValue (K.S.ξ P.1) E w K.sig ⟨y, s, t, b⟩ = stp K z s t (b * K.sig) P E
def SlopeLawsAtOneStdScale : Prop := ∀ {A : Host} (T : Template) (K : Ctx A T.n) (s : WittJets.Scale) (m Q' : ℕ), K.Std →
  E.MachineQ.Hyp T s m → OnePlace T → K.Q = 100 * m ^ 3 → K.Q ^ 13 ≤ Q' → SlopeLawsAt A.F T s m Q' K.J

end AbcNumberFields.DegreeFree.Layer
