import GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.ContractedBandChain
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Bundle

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule Boxes

variable {K F P : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r j : ℕ} {D₀ : S.Excess} (B : Bundle S r D₀) {u v R D U V : P → ℝ} {x ξ : Fˣ}

theorem row_iter (mU : U ∈ S.cone) (mV : V ∈ S.cone) : ∀ (a b : ℕ) {D}, D ∈ S.cone →
    B.row (D + (a + b + r) • (U ⊔ V)) ≤ B.row (D + a • U + (b + r) • (U ⊔ V)) ⊔ B.row (D + b • V + (a + r) • (U ⊔ V))
  | 0, _, _, _ => le_sup_of_le_left B.congr
  | _ + 1, 0, _, _ => le_sup_of_le_right B.congr
  | a + 1, b + 1, _, m => (B.congr).trans <| (B.skoda (add_mem m (nsmul_mem (S.sup_mem mU mV) (a + b + 1))) mU mV).trans <| sup_le
    ((B.congr).trans <| (row_iter mU mV a (b + 1) (add_mem m mU)).trans <| sup_le_sup B.congr <| B.mono <| sub_nonneg.1 <| (sub_nonneg.2 (le_sup_left : U ≤ U ⊔ V)).trans_eq (by module))
    ((B.congr).trans <| (row_iter mU mV (a + 1) b (add_mem m mV)).trans <| sup_le_sup (B.mono <| sub_nonneg.1 <| (sub_nonneg.2 (le_sup_right : V ≤ U ⊔ V)).trans_eq (by module)) B.congr)

variable (S u x) in
structure IsScalar : Prop where
  central (a) : Commute x.1 a
  mem : u ∈ S.cone ∧ x.1 ∈ S.sec u
  inv_mem : -u ∈ S.cone ∧ x⁻¹.1 ∈ S.sec (-u)

theorem IsScalar.map_row (h : IsScalar S u x) (D) : ∀ n : ℕ, (B.row D).map (B.φ x ^ n) = B.row (D + n • u)
  | 0 => by simp [Module.End.one_eq_id]
  | n + 1 => by
    rw [pow_succ', ← Chain.map_map, h.map_row D n, succ_nsmul, ← add_assoc]
    exact (B.keeps _ h.2.1 h.2.2).antisymm fun w m => ⟨_, B.congr (by module) (B.keeps _ h.3.1 h.3.2 (mem_map_of_mem m)), by rw [← Module.End.mul_apply, ← map_mul]; simp⟩

variable (v R D) in
def twists (s : ℕ) : B.Sub := ⨆ n : ℕ, B.row (D + (s + r) • v⁺ + n • R⁺)

theorem row_le_twists {s} (n : ℕ) (l : U ≤ D + (s + r) • v⁺ + n • R⁺ := by exact le_of_eq (by module)) : B.row U ≤ twists B v R D s := le_iSup_of_le n (B.mono l)

variable [Limit.Divisors P] (h : IsBranch u v R j) (slow : IsScalar S u x) (fast : IsScalar S v ξ) (mR : R ∈ S.cone) (mD : D ∈ S.cone)

end FormsAsCovers.Summit.Far.Long
