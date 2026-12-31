import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.Cocycles

noncomputable section
namespace ProPGrothendieck.SO.M
open Filter Topology AbsoluteGrothendieck.SecondMomentDistributions MulAction
open ProPGrothendieck.MarkedSurfaceGroups (MarkedGroupWithDouble)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
section
variable {D X A : Type} [Group D] [MulAction D X] [Group A]
structure CentralCocycle (D X A : Type) [Group D] [MulAction D X] [Group A] where
  ω : D → D → X → A
  ce : ∀ g h x a, a * ω g h x = ω g h x * a
  o1 : ∀ g x, ω 1 g x = 1
  o2 : ∀ g x, ω g 1 x = 1
  co : ∀ g h k x, ω g h x * ω (g * h) k x = ω h k (g⁻¹ • x) * ω g (h * k) x
def CentralCocycle.P (_ : CentralCocycle D X A) := (X → A) × D
variable (C : CentralCocycle D X A)
instance : Group C.P where
  mul a b := (fun x => a.1 x * b.1 (a.2⁻¹ • x) * C.ω a.2 b.2 x, a.2 * b.2)
  one := (1, 1)
  inv a := (fun x => (C.ω a.2⁻¹ a.2 x)⁻¹ * (a.1 (a.2 • x))⁻¹, a.2⁻¹)
  mul_assoc a b c := Prod.ext (funext fun x => show a.1 x * b.1 (a.2⁻¹ • x) * C.ω a.2 b.2 x * c.1 ((a.2 * b.2)⁻¹ • x) * C.ω (a.2 * b.2) c.2 x =
    a.1 x * (b.1 (a.2⁻¹ • x) * c.1 (b.2⁻¹ • a.2⁻¹ • x) * C.ω b.2 c.2 (a.2⁻¹ • x)) * C.ω a.2 (b.2 * c.2) x by
      rw [mul_inv_rev, mul_smul, mul_assoc _ (C.ω a.2 b.2 x), ← C.ce, ← mul_assoc, mul_assoc _ (C.ω a.2 b.2 x), C.co]; simp only [mul_assoc]) (mul_assoc a.2 _ _)
  one_mul a := Prod.ext (funext fun x => show 1 * a.1 ((1 : D)⁻¹ • x) * C.ω 1 a.2 x = _ by simp [C.o1]) (one_mul a.2)
  mul_one a := Prod.ext (funext fun x => show a.1 x * 1 * C.ω a.2 1 x = _ by simp [C.o2]) (mul_one a.2)
  inv_mul_cancel a := Prod.ext (funext fun x => show (C.ω a.2⁻¹ a.2 x)⁻¹ * (a.1 (a.2 • x))⁻¹ * a.1 (a.2⁻¹⁻¹ • x) * C.ω a.2⁻¹ a.2 x = 1 by simp) (inv_mul_cancel a.2)
end
theorem tendsto_pow_prime_pow_one_of_proP {p : ℕ} {A : Type} [Group A] [TopologicalSpace A] [MeasureValuedCocycles.Pf A] (h : ProP p A) (a : A) : Tendsto (fun n : ℕ => a ^ p ^ n) atTop (𝓝 1) := fun U u => by
  obtain ⟨N, n1, n2, n3⟩ := V.exists_open_normal_subset₂ isOpen_interior (mem_interior_iff_mem_nhds.2 u)
  obtain ⟨e, k⟩ := h N n1 n2
  exact (eventually_ge_atTop e).mono fun n l => interior_subset (n3 (show a ^ p ^ n ∈ N by rw [← Nat.add_sub_cancel' l, pow_add, pow_mul, ← k]; exact pow_mem (N.pow_index_mem a) _))
theorem proP_multiplicative_padicInt₃ {p : ℕ} [Fact p.Prime] : ProP p (Multiplicative ℤ_[p]) := fun N o _ => by
  have := N.quotient_finite_of_isOpen o
  refine IsPGroup.iff_card.1 fun z => z.inductionOn' fun z => ?_
  have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)).mul_const z.toAdd
  rw [zero_mul] at this
  exact (this.eventually_mem (o.mem_nhds (one_mem N))).exists.imp fun n m => (QuotientGroup.eq_one_iff (z ^ p ^ n)).2 (by convert (m : Multiplicative.ofAdd _ ∈ N); rw [← Nat.cast_pow, ← nsmul_eq_mul]; rfl)
end ProPGrothendieck.SO.M
