import Functoriality.SmallRank.PadicGroups.LocalSections.SphericalSection
import Functoriality.SmallRank.Statements.SymplecticTransfer.PrimitiveLocalStatements
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Functoriality.SmallRank.PadicGroups.MetaplecticCover.UnipotentSquareRoots
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
namespace G1
theorem exists_inner_eq_on_finite_set {V : Type} [AddCommGroup V] [Module ℂ V] (ip : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (pos : ∀ x, x ≠ 0 → 0 < (ip x x).re) (S : Set V) (hS : S.Finite) (φ : V →ₗ[ℂ] ℂ) :
    ∃ x, ∀ y ∈ S, ip x y = φ y := by
  let W := Submodule.span ℂ S
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ hS
  let D : Submodule ℂ (Module.Dual ℂ W) :=
    { carrier := {f | ∃ x, f = (ip x).domRestrict W}
      zero_mem' := ⟨0, by simp; rfl⟩
      add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, by ext; simp⟩
      smul_mem' := by rintro c _ ⟨x, rfl⟩; exact ⟨starRingEnd ℂ c • x, by ext; simp⟩ }
  have h0 : D.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]; intro y hy
    by_contra z
    have h1 := (Submodule.mem_dualCoannihilator _).1 hy _ ⟨y.1, rfl⟩
    have h2 := pos y.1 fun e => z (Subtype.ext e)
    rw [show ip y.1 y.1 = 0 from h1] at h2; simp at h2
  have h1 : D = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := D), h0, Submodule.dualAnnihilator_bot]
  obtain ⟨x, hx⟩ : φ.domRestrict W ∈ D := h1 ▸ Submodule.mem_top
  exact ⟨x, fun y hy => (congrArg (fun f => f ⟨y, Submodule.subset_span hy⟩) hx).symm⟩
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} (𝔣 : Fam n v)
theorem cof_tprod (x y : ∀ i, (𝔣.δ i).V) :
    𝔣.cof x (PiTensorProduct.tprod ℂ y) = ∏ i, (𝔣.δ i).ip (x i) (y i) := by simp [Fam.cof]
theorem cof_sep (y : 𝔣.Y) (h : ∀ x, 𝔣.cof x y = 0) : y = 0 := by
  have hy : y ∈ Submodule.span ℂ (Set.range (PiTensorProduct.tprod ℂ)) := by
    rw [PiTensorProduct.span_tprod_eq_top]; trivial
  obtain ⟨m, c, t, rfl⟩ := Submodule.mem_span_set'.1 hy
  choose s hs using fun j => (t j).2
  let b := fun i => Module.Basis.ofVectorSpace ℂ (𝔣.δ i).V
  refine (Basis.piTensorProduct b).ext_elem fun p => ?_
  choose x hx using fun i => exists_inner_eq_on_finite_set (𝔣.δ i).ip (𝔣.δ i).ip_pos (Set.range fun j => s j i)
    (Set.finite_range _) ((b i).coord (p i))
  have := h x
  simp only [← hs, map_sum, map_smul, cof_tprod] at this ⊢
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, map_zero, Finsupp.zero_apply,
    Basis.piTensorProduct_repr_tprod_apply]
  rw [← this]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (Finset.prod_congr rfl fun i _ => (hx i _ ⟨j, rfl⟩).symm)
end G1
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
namespace G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ)
open LA
def e (x : M.G) : ℂ := θ M (oS n v) x
def InP (g : Sp n (Fv F v)) : Prop := g.val.toBlocks₂₁ = 0
theorem InP.mul {g h : Sp n (Fv F v)} (hg : InP g) (hh : InP h) : InP (g * h) :=
  (sieg (Fin n) _).mul_mem hg hh
end G1
end SymplecticTransfer
end
end
