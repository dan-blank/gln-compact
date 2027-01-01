import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.Hypotheses.Compatibility
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.f43
variable {x : LocalCorrespondence.LF} {n : ℕ}

def HasIntegralEntries₃ (M : Matrix (Fin n) (Fin n) x.K) : Prop := ∀ a b, Valued.v (M a b) ≤ 1

theorem HasIntegralEntries₃.one : HasIntegralEntries₃ (x := x) (1 : Matrix (Fin n) (Fin n) x.K) := fun a b => by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem HasIntegralEntries₃.mul {M N : Matrix (Fin n) (Fin n) x.K} (hM : HasIntegralEntries₃ M) (hN : HasIntegralEntries₃ N) : HasIntegralEntries₃ (M * N) := fun a b => by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun c _ => ?_
  rw [map_mul]; exact mul_le_one' (hM a c) (hN c b)

theorem HasIntegralEntries₃.add {M N : Matrix (Fin n) (Fin n) x.K} (hM : HasIntegralEntries₃ M) (hN : HasIntegralEntries₃ N) : HasIntegralEntries₃ (M + N) := fun a b =>
  Valuation.map_add_le _ (hM a b) (hN a b)

theorem mem_integralGL_iff_hasIntegralEntries {g : GL (Fin n) x.K} : g ∈ RamanujanSelberg.KO x.v n ↔ HasIntegralEntries₃ g.val ∧ HasIntegralEntries₃ (g⁻¹).val := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun a b => (u.val a b).2, fun a b => ?_⟩
    rw [← map_inv]
    exact ((u⁻¹).val a b).2
  · rintro ⟨h1, h2⟩
    let O := x.v.adicCompletionIntegers x.F
    let M : Matrix (Fin n) (Fin n) O := Matrix.of fun a b => ⟨g.val a b, h1 a b⟩
    let N : Matrix (Fin n) (Fin n) O := Matrix.of fun a b => ⟨(g⁻¹).val a b, h2 a b⟩
    have hinj : Function.Injective (O.subtype.mapMatrix : Matrix (Fin n) (Fin n) O →+* _) := fun A B h => by
      exact Matrix.ext fun a b => Subtype.ext (congrFun (congrFun h a) b)
    have hM : O.subtype.mapMatrix M = g.val := rfl
    have hN : O.subtype.mapMatrix N = (g⁻¹).val := rfl
    have e1 : M * N = 1 := hinj (by rw [map_mul, map_one, hM, hN, Units.mul_inv])
    have e2 : N * M = 1 := hinj (by rw [map_mul, map_one, hM, hN, Units.inv_mul])
    exact ⟨⟨M, N, e1, e2⟩, Units.ext rfl⟩
