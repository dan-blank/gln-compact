import AbcConjecture.NumberFields.Plan.Part01

noncomputable section
namespace AbcNumberFields.E.MachineQ
open AbcFoundations
open AbcFoundations.WittJets (LatticeWord Scale)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

variable (T : AbcNumberFields.Template)

def PointWithRole : Type := T.V × Bool
instance : Zero (PointWithRole T) := ⟨(T.o, false)⟩
abbrev At : Type := G.Atom T.dep (PointWithRole T)
def At.IsOccurringAtom (m : ℕ) (a : At T) : Prop := (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
  |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)
def At.Fixed (a : At T) : Prop := a.y = 0 ∧ a.s ≤ a.t
def At.For : Option T.V → At T → Prop
  | some z, a => a.y = (z, true) ∨ At.Fixed T a
  | none, a => a.y.2 = false
def up (s : Scale) (b : Bool) (x : LatticeWord (AbcNumberFields.Letter T.ι T.V)) : LatticeWord (At T) :=
  x.bind fun a => G.Scale.S T.dep s (G.mapPt (fun v => ((v, b) : PointWithRole T)) a)

structure WordSlopeLaws (s : Scale) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  𝔏 : Type
  [rk : RkLat 𝔏]
  val : At T → 𝔏
  Ψ : Option T.V → 𝔏 → ℝ
  io : 𝔏 → 𝔏 → ℝ
  ix : AbcNumberFields.Rule T.ι T.V → AbcNumberFields.RulePlace T.ι T.V → 𝔏 → 𝔏 → ℝ
  iota_nonneg₂ : ∀ x x' : LatticeWord (At T), 0 ≤ io (x.eval val) (x'.eval val)
  slopeIndexLe : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S', ix r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * ValLat.rel S S'
  slopeIndexTriangle : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'', ix r f S S'' ≤ ix r f S S' + ix r f S' S''
  slopeIndexSup : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : LatticeWord (At T)) S, ix r f (x.eval val ⊔ x'.eval val) S ≤
    ix r f (x.eval val) S + ix r f (x'.eval val) S + io (x.eval val) (x'.eval val)
  slopeIndexInf : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : LatticeWord (At T)) S, ix r f S (x.eval val ⊓ x'.eval val) ≤
    ix r f S (x.eval val) + ix r f S (x'.eval val) + io (x.eval val) (x'.eval val)
  top : ∀ v (x : LatticeWord (At T)), x.All (At.IsOccurringAtom T m) → wordSize₂ x ≤ w → Ψ v (x.eval val) ≤ ε
  super : ∀ v (x x' : LatticeWord (At T)), Ψ v (x.eval val) + Ψ v (x'.eval val) + io (x.eval val) (x'.eval val) ≤
    Ψ v (x.eval val ⊔ x'.eval val) + Ψ v (x.eval val ⊓ x'.eval val) + ε
  tight : ∀ v a, At.IsOccurringAtom T m a → At.For T v a → -ε ≤ Ψ v (val a)
  con : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ix r f (val (G.Scale.near T.dep s ((r.z, true) : PointWithRole T) {f.ϖ} r.θ))
    (val (G.Scale.near T.dep s (0 : PointWithRole T) {f.ϖ} (f.g + r.θ))) ≤ ε
  liouville₂ : ∀ r ∈ T.rules, ∀ x x' : LatticeWord (At T), x.All (At.IsOccurringAtom T m) → x'.All (At.IsOccurringAtom T m) → x.All (At.For T (some r.z)) →
    x'.All (At.For T none) → wordSize₂ x + wordSize₂ x' ≤ w →
    (∀ β, x.eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval val ⊔ x'.eval val) ⊓ val (G.Scale.cut T.dep s r.ω r.γ) ≤ x'.eval val →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) * ValLat.rel (x.eval val) (x'.eval val) ≤
      (r.pl.map fun f => ix r f (x.eval val) (x'.eval val)).sum - Ψ (some r.z) (x.eval val) - Ψ none (x'.eval val) + ε
attribute [instance] WordSlopeLaws.rk

def words (s : Scale) : List (LatticeWord (At T)) := T.rules.flatMap fun r =>
  up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]

variable {T}
structure Hyp (T : AbcNumberFields.Template) (s : Scale) (m : ℕ) : Prop where
  wf : T.IsWellFormedTemplate
  tau : ∀ l, T.τ l ≤ 1
  k : T.k ≤ m
  A : s.A ≤ m
  e : s.ε ≤ 1
  N : s.N ≤ 1
  mN : 1 ≤ m * s.N

variable (T)
def WordSlopeLaws.ev {s : Scale} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : WordSlopeLaws T s m dp w ε) (b : Bool)
    (x : LatticeWord (AbcNumberFields.Letter T.ι T.V)) : L.𝔏 :=
  (up T s b x).eval L.val

end AbcNumberFields.E.MachineQ
