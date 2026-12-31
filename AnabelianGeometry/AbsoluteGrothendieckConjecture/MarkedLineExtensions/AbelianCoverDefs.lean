import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Statement

namespace AbsoluteGrothendieck.LocalLinesDensityOne
open NumberField IsDedekindDomain AbsoluteGrothendieck.DegreeOnePrimeRigidity AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1
open scoped IntermediateField
noncomputable section

section Ln
variable (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
def AtI (O : ValuationSubring Ω) : Prop := (∀ c : K, algebraMap K Ω c ∈ O) ∧ algebraMap (RatFunc K) Ω RatFunc.X ∉ O
end Ln

section Gl
variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (pr : E →* AbsGaloisGroup₂ k)
  (ε : ℕ+ → Kb k) {m : ℕ} (x : Fin (m + 3) → E)
def Uab (M : ℕ+) : Subgroup E where
  carrier := {f | f ∈ pr.ker ∧ ∀ l : E → ZMod M, IsCharacterModOn pr.ker M l → l f = 0}
  one_mem' := ⟨pr.ker.one_mem, fun l hl => by
    have h := hl.2 1 pr.ker.one_mem 1 pr.ker.one_mem
    rw [one_mul] at h
    exact left_eq_add.1 h⟩
  mul_mem' := fun {a b} ha hb => ⟨pr.ker.mul_mem ha.1 hb.1, fun l hl => by
    rw [hl.2 a ha.1 b hb.1, ha.2 l hl, hb.2 l hl, add_zero]⟩
  inv_mem' := fun {a} ha => ⟨pr.ker.inv_mem ha.1, fun l hl => by
    have h1 := hl.2 1 pr.ker.one_mem 1 pr.ker.one_mem
    rw [one_mul] at h1
    have h := hl.2 a ha.1 a⁻¹ (pr.ker.inv_mem ha.1)
    rw [mul_inv_cancel, left_eq_add.1 h1, ha.2 l hl, zero_add] at h
    exact h.symm⟩

variable (p : ℕ) [Fact p.Prime] (ι : Kb k →+* Qb p)
def Gam : Subgroup (E × padicAbsGaloisGroup p) where
  carrier := {g | ∀ z : Kb k, ι (pr g.1 z) = g.2 (ι z)}
  one_mem' := fun z => by simp
  mul_mem' := fun {a b} ha hb z => by
    have h1 := ha (pr b.1 z)
    have h2 := hb z
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, AlgEquiv.mul_apply]
    rw [h1, h2]
  inv_mem' := fun {a} ha z => by
    have h1 := ha ((pr a.1)⁻¹ z)
    have h2 : pr a.1 ((pr a.1)⁻¹ z) = z := (pr a.1).apply_symm_apply z
    rw [h2] at h1
    simp only [Prod.fst_inv, Prod.snd_inv, map_inv]
    rw [h1]
    exact (a.2.symm_apply_apply _).symm

variable (M : ℕ+) {F1 : Type} [Group F1] [TopologicalSpace F1] (q : Uab pr M →* F1) {G1 : Subgroup (padicAbsGaloisGroup p)}
  (ρ1 : G1 →* MulAut F1) (s : G1 →* E) {n' : ℕ} (y1 : Fin n' → F1) (cb : Fin n' → Fin (m + 3)) (tb : Fin n' → E)
end Gl

end
end AbsoluteGrothendieck.LocalLinesDensityOne
