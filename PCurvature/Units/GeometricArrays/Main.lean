import PCurvature.Units.GeometricArrays.FactorialsBinomials
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace PCurvatureTheory.Diag
open Finset
variable {p : ℕ} [Fact p.Prime] {X Y ι : Type} [Index X] [Index Y] [Fintype ι] {J : Type*}

namespace GeoSeries
variable {f g : PowerSeries ℂ_[p]}

theorem coeff (hf : GeoSeries f) {a : X → ℕ} (ha : Lin a) : Geo fun x => PowerSeries.coeff (a x) f :=
  Geo.comp (f := fun n => PowerSeries.coeff n f) hf ha

theorem monomial (k : ℕ) (c : ℂ_[p]) : GeoSeries (PowerSeries.monomial k c) := by
  simp only [GeoSeries, PowerSeries.coeff_monomial]; exact .ite (.eq .id (.const k)) (.const c) (.const 0)

theorem C (c : ℂ_[p]) : GeoSeries (PowerSeries.C c) := by simpa using monomial 0 c
protected theorem X : GeoSeries (PowerSeries.X : PowerSeries ℂ_[p]) := monomial 1 1
theorem add (hf : GeoSeries f) (hg : GeoSeries g) : GeoSeries (f + g) := (Geo.add hf hg).congr (by simp)

theorem mul (hf : GeoSeries f) (hg : GeoSeries g) : GeoSeries (f * g) := by
  simp only [GeoSeries, PowerSeries.coeff_mul]
  exact .sum_antidiagonal .id ((hf.coeff Lin.id.snd.fst).mul (hg.coeff Lin.id.snd.snd))

variable (p) in
noncomputable def ring : Subalgebra ℂ_[p] (PowerSeries ℂ_[p]) where
  carrier := {f | GeoSeries f}
  mul_mem' := mul
  add_mem' := add
  algebraMap_mem' := C

theorem zero : GeoSeries (0 : PowerSeries ℂ_[p]) := (ring p).zero_mem
theorem one : GeoSeries (1 : PowerSeries ℂ_[p]) := (ring p).one_mem
theorem sub (hf : GeoSeries f) (hg : GeoSeries g) : GeoSeries (f - g) := (ring p).sub_mem hf hg
theorem pow (hf : GeoSeries f) (n : ℕ) : GeoSeries (f ^ n) := (ring p).pow_mem hf n
theorem sum (s : Finset J) {f : J → PowerSeries ℂ_[p]} (hf : ∀ i, GeoSeries (f i)) : GeoSeries (∑ i ∈ s, f i) := (ring p).sum_mem fun i _ => hf i
theorem prod (s : Finset J) {f : J → PowerSeries ℂ_[p]} (hf : ∀ i, GeoSeries (f i)) : GeoSeries (∏ i ∈ s, f i) := (ring p).prod_mem fun i _ => hf i

theorem coe (P : Polynomial ℂ_[p]) : GeoSeries (P : PowerSeries ℂ_[p]) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simpa using hP.add hQ
  | monomial k c => simpa using monomial k c

theorem matrix_mul {α β : Type*} {A : Matrix α ι (PowerSeries ℂ_[p])} {B : Matrix ι β (PowerSeries ℂ_[p])}
    (hA : ∀ a b, GeoSeries (A a b)) (hB : ∀ a b, GeoSeries (B a b)) (a b) : GeoSeries ((A * B) a b) :=
  sum univ fun c => (hA a c).mul (hB c b)

theorem det [DecidableEq ι] {A : Matrix ι ι (PowerSeries ℂ_[p])} (hA : ∀ a b, GeoSeries (A a b)) : GeoSeries A.det := by
  rw [Matrix.det_apply']
  exact sum _ fun _ => mul (intCast_mem (ring p) _) (prod _ fun _ => hA _ _)

end GeoSeries

namespace GeoOp
variable {F G : X → Module.End ℂ_[p] (MvPolynomial ι ℂ_[p])}

theorem congr (hF : GeoOp F) (h : ∀ x, F x = G x) : GeoOp G := funext h ▸ hF

theorem entry (hF : GeoOp F) {φ : Y → X} {a b : Y → ι →₀ ℕ} (hφ : Lin φ) (ha : Lin a) (hb : Lin b) :
    Geo fun y => (F (φ y) (MvPolynomial.monomial (a y) 1)).coeff (b y) := by
  have := Geo.comp hF (hφ.prodMk (ha.prodMk hb)); exact this

theorem comp (hF : GeoOp F) {φ : Y → X} (hφ : Lin φ) : GeoOp fun y => F (φ y) := hF.entry (hφ.comp Lin.id.fst) Lin.id.snd.fst Lin.id.snd.snd

theorem coeff_eq (T : Module.End ℂ_[p] (MvPolynomial ι ℂ_[p])) (v : MvPolynomial ι ℂ_[p]) (b : ι →₀ ℕ) :
    ∑ a ∈ v.support, v.coeff a * (T (MvPolynomial.monomial a 1)).coeff b = (T v).coeff b := by
  conv_rhs => rw [v.as_sum, map_sum, MvPolynomial.coeff_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← smul_eq_mul, ← MvPolynomial.coeff_smul, ← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

theorem coeff (hF : GeoOp F) (v : MvPolynomial ι ℂ_[p]) {b : X → ι →₀ ℕ} (hb : Lin b) : Geo fun x => (F x v).coeff (b x) :=
  (Geo.finset_sum v.support fun a => (Geo.const (v.coeff a)).mul (hF.entry .id (.const a) hb)).congr fun _ => coeff_eq ..

theorem zero : GeoOp fun _ : X => (0 : Module.End ℂ_[p] (MvPolynomial ι ℂ_[p])) := (Geo.const 0).congr (by simp)

theorem one : GeoOp fun _ : X => (1 : Module.End ℂ_[p] (MvPolynomial ι ℂ_[p])) := by
  classical exact (Geo.ite (.eq Lin.id.snd.fst Lin.id.snd.snd) (.const 1) (.const 0)).congr (by simp)

theorem add (hF : GeoOp F) (hG : GeoOp G) : GeoOp fun x => F x + G x := (Geo.add hF hG).congr (by simp)
theorem sub (hF : GeoOp F) (hG : GeoOp G) : GeoOp fun x => F x - G x := (Geo.sub hF hG).congr (by simp)
theorem smul {c : X → ℂ_[p]} (hc : Geo c) (hF : GeoOp F) : GeoOp fun x => c x • F x := ((hc.comp Lin.id.fst).mul hF).congr (by simp)

theorem mul (hF : GeoOp F) (hG : GeoOp G) : GeoOp fun x => F x * G x := by
  refine Geo.congr (.sum_of_support ?_ _ fun z a ha => ?_) fun z => coeff_eq (F z.1) (G z.1 (.monomial z.2.1 1)) z.2.2
  · exact (hG.entry Lin.id.fst.fst Lin.id.fst.snd.fst Lin.id.snd).mul (hF.entry Lin.id.fst.fst Lin.id.snd Lin.id.fst.snd.snd)
  · rw [MvPolynomial.notMem_support_iff.1 ha, zero_mul]

theorem ite {P : X → Prop} [DecidablePred P] (hP : GeoPred p P) (hF : GeoOp F) (hG : GeoOp G) : GeoOp fun x => if P x then F x else G x :=
  (Geo.ite (hP.comp Lin.id.fst) hF hG).congr fun z => by by_cases P z.1 <;> simp [*]

theorem sum_of_support {F : X → Y → Module.End ℂ_[p] (MvPolynomial ι ℂ_[p])} (hF : GeoOp fun z : X × Y => F z.1 z.2) (s : X → Finset Y)
    (h : ∀ x, ∀ y ∉ s x, F x y = 0) : GeoOp fun x => ∑ y ∈ s x, F x y := by
  simp only [GeoOp, LinearMap.sum_apply, MvPolynomial.coeff_sum]
  refine .sum_of_support ?_ _ fun z y hy => by simp [h _ _ hy]
  exact hF.entry (Lin.id.fst.fst.prodMk Lin.id.snd) Lin.id.fst.snd.fst Lin.id.fst.snd.snd

theorem sum {s : X → Finset Y} {F : X → Y → Module.End ℂ_[p] (MvPolynomial ι ℂ_[p])} (hs : GeoPred p fun z : X × Y => z.2 ∈ s z.1)
    (hF : GeoOp fun z : X × Y => F z.1 z.2) : GeoOp fun x => ∑ y ∈ s x, F x y := by
  classical
  exact (sum_of_support (F := fun x y => if y ∈ s x then F x y else 0) (ite hs hF zero) s (by simp +contextual)).congr (by simp)

theorem sum_range {a : X → ℕ} {F : X → ℕ → Module.End ℂ_[p] (MvPolynomial ι ℂ_[p])} (ha : Lin a) (hF : GeoOp fun z : X × ℕ => F z.1 z.2) :
    GeoOp fun x => ∑ n ∈ range (a x), F x n := sum (s := fun x => range (a x)) (.mem_range ha) hF

theorem sum_antidiagonal [AddCommMonoid Y] [AddIndex Y] [HasAntidiagonal Y] {a : X → Y} {F : X → Y × Y → Module.End ℂ_[p] (MvPolynomial ι ℂ_[p])}
    (ha : Lin a) (hF : GeoOp fun z : X × Y × Y => F z.1 z.2) : GeoOp fun x => ∑ y ∈ antidiagonal (a x), F x y :=
  sum (s := fun x => antidiagonal (a x)) (.mem_antidiagonal ha) hF

theorem expand {F : ℕ → Module.End ℂ_[p] (MvPolynomial ι ℂ_[p])} (hF : GeoOp F) {c : ℕ} (hc : c ≠ 0) :
    GeoOp fun n : ℕ => if c ∣ n then F (n / c) else 0 :=
  ite (.dvd hc .id) ((sum (s := fun n : ℕ => {n / c}) (F := fun _ => F) ((GeoPred.eq_div hc Lin.id.snd Lin.id.fst).congr (by simp))
    (hF.comp Lin.id.snd)).congr (by simp)) zero

end GeoOp

end PCurvatureTheory.Diag
