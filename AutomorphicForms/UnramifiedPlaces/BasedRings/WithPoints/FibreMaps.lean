import AutomorphicForms.UnramifiedPlaces.BasedRings.WithPoints.BasisExistence
import AutomorphicForms.UnramifiedPlaces.BasedRings.Chamber.SymmetricGroup
open Filter Topology MeasureTheory MonoidAlgebra
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section
namespace UnramifiedPlaces.N.BasedRingsWithPoints.PointedBasedRing
open ChamberAlternants
variable {n : ℕ}
def mon (a : Fin n → Circle) (η : WeightLattice n) : Circle := ∏ i, a i ^ η i
def pu (a : Fin n → Circle) : WeightLaurentPolynomials n →+* PointCoefficients := (AddMonoidAlgebra.lift ℤ PointCoefficients (WeightLattice n) ((of ℤ Circle).comp ⟨⟨fun η => mon a η.toAdd, by simp [mon]⟩, by simp [mon, zpow_add, Finset.prod_mul_distrib]⟩)).toRingHom
theorem pushforward_single₃ (a : Fin n → Circle) (η r) : pu a (.single η r) = single (mon a η) r := by simp [pu]; rfl
theorem coeff_pu_eq_mapDomain (a : Fin n → Circle) (f) : (pu a f).coeff = f.coeff.mapDomain (mon a) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g p q => simp [p, q, Finsupp.mapDomain_add]
  | single η r => simp [pushforward_single₃]
theorem pushforward_bar (a : Fin n → Circle) (f) : pu a (bar f) = ad (-1) (pu a f) := DFunLike.congr_fun (show (pu a).comp bar = (ad (-1)).comp (pu a) from AddMonoidAlgebra.ringHom_ext
  (by simp [ad, pushforward_single₃, mon, bar, mp]) (by simp [ad, pushforward_single₃, mon, bar, mp])) f
namespace Pre
variable (P : Pre) (α : P.I → Fin n → Circle)
def Iso (f : WeightLaurentPolynomials n) (W : Multiset P.E) : Prop := ∀ i, pu (α i) f = (W.map (P.p · i)).sum
variable {P α}
theorem Iso.mul {f g W V} (a : P.Iso α f W) (b : P.Iso α g V) : P.Iso α (f * g) (W.bind fun u => V.bind fun v => (P.mul u v).choose) := fun i => by
  simp only [map_mul, a i, b i, Multiset.map_bind, Multiset.sum_bind, p, ← (P.mul _ _).choose_spec i, Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]
theorem Iso.bar {f W} (a : P.Iso α f W) : P.Iso α (ChamberAlternants.bar f) (W.map fun u => (P.dual u).choose) := fun i => by
  simp only [pushforward_bar, a i, map_multiset_sum, Multiset.map_map, Function.comp_def, p, (P.dual _).choose_spec i]
theorem Iso.one : P.Iso α 1 {P.o} := fun i => by simp [p, P.one]
variable {b s σ} (h : P.Bas b s σ)
include h
end Pre
end UnramifiedPlaces.N.BasedRingsWithPoints.PointedBasedRing
