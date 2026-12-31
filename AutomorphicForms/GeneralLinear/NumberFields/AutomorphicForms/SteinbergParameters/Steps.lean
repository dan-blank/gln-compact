import AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.Defs
import AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.Statement
import GaussianModel.SteinbergRankThree.Statement

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi)
open SteinbergRankThree.Statement (Adeles)
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def piI (v : Pl k) (n : ℕ) (j : ℤ) : Set (AdicGeneralLinear v n) :=
  {g | ‖g.val.det‖ = q v ^ (-j) ∧ ∀ a b, ‖g.val a b‖ ≤ q v ^ (((a.val : ℝ) - b.val - j) / n + b.val - a.val)}
def Eis (v : Pl k) (p : (v.adicCompletion k)[X]) : Prop := p.Monic ∧ ‖p.coeff 0‖ = (q v)⁻¹ ∧ ∀ i < p.natDegree, ‖p.coeff i‖ < 1
structure IwahoriCosetRules (v : Pl k) (n : ℕ) : Prop where
  zero : piI v n 0 = iwahoriSet₅ v n
  one : 1 ∈ iwahoriSet₅ v n
  mul : ∀ i j, ∀ x ∈ piI v n i, ∀ y ∈ piI v n j, x * y ∈ piI v n (i + j)
  inv : ∀ i, ∀ x ∈ piI v n i, x⁻¹ ∈ piI v n (-i)
  ex : ∀ ϖ, Unif v ϖ → ∃ P ∈ piI v n 1, P ^ n = blockScalarDiagonal n ϖ
  top : ∀ i, IsCompact (piI v n i) ∧ IsOpen (piI v n i)
  eis : ∀ x ∈ piI v n 1, Eis v x.val.charpoly
  irr : ∀ p, Eis v p → Irreducible p
  into : ∀ x : AdicGeneralLinear v n, Eis v x.val.charpoly → ∃ g, g⁻¹ * x * g ∈ piI v n 1
  rigid : ∀ x ∈ piI v n 1, ∀ g, g⁻¹ * x * g ∈ piI v n 1 → ∃ j, g ∈ piI v n j

variable (S : Finset (Pl k))
def cut : Ad k →ₙ+* Ad k where
  toFun x := (x.1, ⟨fun v => if v ∈ S then 0 else x.2 v, x.2.2.mono fun v h => by dsimp only; split_ifs; exacts [zero_mem _, h]⟩)
  map_zero' := Prod.ext rfl (Subtype.ext (funext fun v => ite_self _))
  map_add' x y := Prod.ext rfl (Subtype.ext (funext fun v => by
    change (if v ∈ S then 0 else x.2 v + y.2 v) = (if v ∈ S then 0 else x.2 v) + (if v ∈ S then 0 else y.2 v); split_ifs <;> simp))
  map_mul' x y := Prod.ext rfl (Subtype.ext (funext fun v => by
    change (if v ∈ S then 0 else x.2 v * y.2 v) = (if v ∈ S then 0 else x.2 v) * (if v ∈ S then 0 else y.2 v); split_ifs <;> simp))
def off : G k n →* G k n := emb (cut S)
theorem ordAt_mul {v : Pl k} (x y : (v.adicCompletion k)ˣ) : Arcs.ordAt (x * y).val = Arcs.ordAt x.val + Arcs.ordAt y.val := by
  simp [Arcs.ordAt, WithZero.log_mul, add_comm]
def ordersOn₂ : (Ad k)ˣ →* Multiplicative (S → ℤ) := MonoidHom.mk' (fun z => .ofAdd fun v => Arcs.ordAt (Units.map (pv v.1).toMonoidHom z).val) fun x y => by
  simp only [map_mul, ordAt_mul]; rfl
variable (n)
abbrev AwayPartTimesOrders : Type := (off (n := n) S).range × Multiplicative (S → ℤ)
instance : MeasurableSpace (AwayPartTimesOrders n S) := borel _
def nu : G k n →* AwayPartTimesOrders n S := (off S).rangeRestrict.prod ((ordersOn₂ S).comp GeneralLinearGroup.det)
def G1 : Subgroup (G k n) := .closure {g | ∀ v ∈ S, ∃ j, gv v g ∈ piI v n j}
variable (k) in
def realScalarOfLogDet (t : ℝ) : G k n := blockScalarDiagonal n (zr k (t / n))
structure IwahoriNormaliserMapRules [AdeleTopologyProperties k] : Prop where
  cut : ∀ x, pinf (cut S x) = pinf x ∧ (∀ v, pv v (cut S x) = if v ∈ S then 0 else pv v x) ∧ cut S x = cut S 1 * x
  off : ∀ g : G k n, glInfiniteComponent (off S g) = glInfiniteComponent g ∧ (∀ v, gv v (off S g) = if v ∈ S then 1 else gv v g) ∧ (g ∈ (off S).range ↔ ∀ v ∈ S, gv v g = 1)
  ord : ∀ (g : G k n) (v : S) (j : ℤ), (nu n S g).2.toAdd v = j ↔ ‖(gv v.1 g).val.det‖ = q v.1 ^ (-j)
  mem : ∀ g, g ∈ G1 n S ↔ ∀ v ∈ S, ∃ j, gv v g ∈ piI v n j
  locallyCompactBorelGroups : LocallyCompactBorelGroup (G k n) ∧ LocallyCompactBorelGroup (AwayPartTimesOrders n S)
  ovr : Over (nu n S) (G1 n S)
  lnd : ∃ l : AwayPartTimesOrders n S → ℝ, Continuous l ∧ ∀ g, l (nu n S g) = lnd g
  zz : (∀ t, RankinSelbergDefinitions.lnd (realScalarOfLogDet k n t) = t) ∧ (∀ s t, realScalarOfLogDet k n (s + t) = realScalarOfLogDet k n s * realScalarOfLogDet k n t) ∧ Continuous (realScalarOfLogDet k n) ∧ ∀ z (g : G k n), Commute (blockScalarDiagonal n z) g
  approx : ∀ z : (Ad k)ˣ, ∃ (ξ : kˣ) (y : (Ad k)ˣ), (∀ v ∈ S, pv v y.val = 1) ∧
    nu n S (blockScalarDiagonal n z) = nu n S (blockScalarDiagonal n (Units.map (algebraMap k (Ad k)).toMonoidHom ξ)) * nu n S (blockScalarDiagonal n y)
variable (D : Type) [DivisionRing D] [Algebra k D]
structure Away where
  θ : Adeles k D →ₗ[Ad k] Matrix (Fin n) (Fin n) (Ad k)
  σ : Matrix (Fin n) (Fin n) (Ad k) →ₗ[Ad k] Adeles k D
  mul : (∀ x y, θ (x * y) = θ x * θ y) ∧ ∀ x y, σ (x * y) = σ x * σ y
  one : θ 1 = cut S 1 • 1 ∧ σ 1 = cut S 1 • 1
  inv : (∀ x, θ (σ x) = cut S 1 • x) ∧ ∀ x, σ (θ x) = cut S 1 • x
variable {n S D}
def IsLatticeEmbedding (j : GL (Fin n) k × Multiplicative ℤ →* G k n) : Prop := ∀ γ a, j (γ, a) = rat γ * realScalarOfLogDet k n a.toAdd
variable (k) [AdeleTopologyProperties k]
def IwahoriCosetRulesAllPlaces : Prop := ∀ (v : Pl k), ∀ n ≥ 1, IwahoriCosetRules v n
def St_nu : Prop := ∀ n ≥ 1, ∀ S : Finset (Pl k), IwahoriNormaliserMapRules n S
def St_like : Prop := ∀ n (v : Pl k) (φ w : G k n → ℂ) a, RamanujanBound.Statement.HasSatake v φ a → Like (finitePlaceEmbedding v) φ (finitePlaceEmbedding v) w → RamanujanBound.Statement.HasSatake v w a
structure St_cls : Prop where
  cusp : ∀ n (w : G k n → ℂ), Continuous w → (∃ C, ∀ g, ‖w g‖ ≤ C) → IsCuspidalFunction₂ w → Grand.Cusp.IsCusp w
  near : ∀ n, ∀ U ∈ 𝓝 (1 : G k n), ∃ m ≠ 0, ∀ κ ∈ RamanujanBound.Cusp.Spectrum.principal n m k, κ ∈ U ∧ glInfiniteComponent κ = 1
  far : ∀ n, ∀ m ≠ 0, ∃ T : Finset (Pl k), ∀ κ : G k n, glInfiniteComponent κ = 1 → (∀ v ∈ T, gv v κ = 1) → (∀ v, gv v κ ∈ KO v n) → κ ∈ RamanujanBound.Cusp.Spectrum.principal n m k
  ram : ∀ n α (φ : G k n → ℂ), Arcs.InClass α φ → φ ≠ 0 → ∀ᶠ v in cofinite, ∀ i, ‖α v i‖ = 1

end GeneralLinearForms.JacquetLanglandsSteinberg
