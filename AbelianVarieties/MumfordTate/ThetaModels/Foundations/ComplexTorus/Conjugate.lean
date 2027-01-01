import AbelianVarieties.MumfordTate.ThetaModels.Foundations.ComplexTorus.Basic
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Constructible.Cone
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.Galois.Embedding
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.Immersion
import AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.Riemann

section

open Abc.Constructible Abc.Holomorphic
namespace Abc.ComplexTorus

open Filter Topology Asymptotics Metric MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ}

noncomputable def mixedMonomial (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r →
    ℂ) (y : Fin 2 → ℂ)
    (b : ℂ) : ℂ :=
  (∏ i, τ i ^ (β (some i)).1) * b ^ (r * d - ∑ i, (β (some i)).1) *
    (y 1 ^ (β none).1 * y 0 ^ (d - β none))

omit [FiniteDimensional ℂ E] in
theorem differentiableOn_finset_prod_complex {V : Set E} {f : Fin r → E → ℂ} (s : Finset (Fin r))
    (h : ∀ i, DifferentiableOn ℂ (f i) V) : DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) V := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).fun_mul ih

omit [FiniteDimensional ℂ E] in
@[fun_prop]
theorem differentiableOn_sectionMonomial {V : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 →
    ℂ} {b : E → ℂ} (d : ℕ)
    (β : Option (Fin r) → Fin (d + 1)) (hτ : DifferentiableOn ℂ τ V) (hy : DifferentiableOn ℂ y V)
    (hb : DifferentiableOn ℂ b V) :
      DifferentiableOn ℂ (fun z => mixedMonomial d β (τ z) (y z) (b z)) V :=
  ((differentiableOn_finset_prod_complex _ fun i => (differentiableOn_pi.1 hτ i).pow _).mul
    (hb.pow _)).mul (((differentiableOn_pi.1 hy 1).pow _).mul ((differentiableOn_pi.1 hy 0).pow _))

variable {A D : Set E} {Λ : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 → ℂ}

structure IsMeromorphicData (A D Λ : Set E) (τ : E → Fin r → ℂ) (y : E → Fin 2 → ℂ) : Prop where
  opn : IsOpen A
  cpt : IsCompact D
  dτ : DifferentiableOn ℂ τ A
  dy : Differentiable ℂ y
  cov : ∀ z, ∃ l ∈ Λ, z - l ∈ D
  per : ∀ l ∈ Λ, ∃ c : E → ℂ, Continuous c ∧ ∀ z, (z + l ∈ A ↔ z ∈ A) ∧ τ (z + l) = τ z ∧
    y (z + l) = c z • y z
  loc : ∀ x, ∃ (V : Set E) (b : E → ℂ) (p : E → Fin r → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → z ∈ A ∧ p z = b z • τ z

end Abc.ComplexTorus

end

section

open Abc.AbelianVariety Abc.Galois Abc.ThetaFunction
namespace Abc.ComplexTorus

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgNumberField} {e : AlgNumbers →+* ℂ} {B : Variety M}
    {w : B.X ⟶ B.X}
  {j : RealVector (Fin g) →+ ValuedPoint B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}

theorem mem_realLattice_iff_exists {x : RealVector (Fin g)} :
    x ∈ realLattice g ↔ ∃ l, x = latticeVector l := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => AddSubgroup.subset_closure ⟨l, h.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [latticeVector]⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨m, rfl⟩ := b
    exact ⟨l + m, by ext <;> simp [latticeVector]⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [latticeVector]⟩

def toRealHom (g : ℕ) : RatVector (Fin g) →+ RealVector (Fin g) :=
  AddMonoidHom.mk' toRealVector fun a b => by ext <;> simp [toRealVector]

theorem nsmul_mem_realLattice_iff {n : ℕ} {a : RatVector (Fin g)} :
    n • toRealVector a ∈ realLattice g ↔ n • a ∈ integralLattice _ := by
  rw [mem_integralLattice_iff_realVector_eq, ← mem_realLattice_iff_exists]
  exact iff_of_eq (congrArg _ (map_nsmul (toRealHom g) n a).symm)

theorem ratCast_mem_realLattice_iff {a : RatVector (Fin g)} :
    toRealVector a ∈ realLattice g ↔ a ∈ integralLattice _ := by
      simpa using nsmul_mem_realLattice_iff (n := 1)

theorem exists_rational_of_nsmul_mem_realLattice {n : ℕ} (hn : n ≠ 0) {x : RealVector (Fin g)}
    (h : n • x ∈ realLattice g) : ∃ a, toRealVector a = x := by
  obtain ⟨l, hl⟩ := mem_realLattice_iff_exists.1 h
  exact exists_realVector_eq_of_rational ⟨n, l, hn, by rw [Nat.cast_smul_eq_nsmul, hl]⟩

theorem exists_rational_restriction_of_maps_realLattice {U : RealVector (Fin g) →ₗ[ℝ] RealVector
    (Fin g)} (h : ∀ l ∈ realLattice g, U l ∈ realLattice g) :
    ∃ U' : RatVector (Fin g) →ₗ[ℚ] RatVector (Fin g),
      (∀ a, toRealVector (U' a) = U (toRealVector a)) ∧ ∀ l ∈ integralLattice _,
      U' l ∈ integralLattice _ := by
  choose f hf using fun a : RatVector (Fin g) => show ∃ b, toRealHom g b = U (toRealHom g a) by
    obtain ⟨m, m0, hm⟩ := exists_nsmul_mem_integralLattice a
    exact exists_rational_of_nsmul_mem_realLattice m0 (map_nsmul U m _ ▸ h _
      (nsmul_mem_realLattice_iff.2 hm))
  refine ⟨(AddMonoidHom.mk' f fun a b => realVector_injective (show toRealHom g _ = toRealHom g _ by
    simp only [map_add, hf])).toRatLinearMap, hf, fun l hl => ratCast_mem_realLattice_iff.1 ?_⟩
  exact (congrArg (· ∈ realLattice g) (hf l)).mpr (h _ (ratCast_mem_realLattice_iff.2 hl))

end Abc.ComplexTorus

end


section
open Abc.AbelianVariety Abc.Galois Abc.ThetaFunction
namespace Abc.ComplexTorus

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgNumberField} {e : AlgNumbers →+* ℂ} {B : Variety M}
    {w : B.X ⟶ B.X}
  {j : RealVector (Fin g) →+ ValuedPoint B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}
section
variable {τ : RingAut ℂ} {a a' a'' b b' : RealVector (Fin g)} {n : ℕ}

theorem mem_integralLattice_iff : a ∈ realLattice g ↔ ∃ l, latticeVector l = a :=
  (SetLike.ext_iff.1 (AddMonoidHom.mk' latticeVector fun _ _ =>
    latticeVector_add _ _).range.closure_eq a :)

variable {A A' : LinearMap.BilinForm ℝ (RealVector (Fin g))}

end

end Abc.ComplexTorus

end
