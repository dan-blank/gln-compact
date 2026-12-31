import GaussianModel.Arakelov.Transfer.Sections

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Eigen
open Filter Topology GaussianVarieties RamanujanBound Arakelov.Transfer
open MvPolynomial (rename)
variable {S : Blocks} {X : Variety Qbar} [e : Embedded X S] {Y : Factor} {D : ℕ} {m : S.Mark}

theorem ideal_conj (σ : Qbar ≃+* Qbar) (q u : ℕ) (m : Y.Mark) (f) : f.map σ.toRingHom ∈ Factor.Mark.ideal (X := Y) (m.map fun p => (MvPolynomial.map σ.toRingHom '' p.1, q * p.2)) u ↔ f ∈ m.ideal (q * u) := by
  rw [Factor.Mark.mem_ideal, Factor.Mark.mem_ideal]
  refine forall_congr' fun j => exists_congr fun k => .trans (iff_of_eq ?_) (Ideal.apply_mem_of_equiv_iff (f := MvPolynomial.mapEquiv Y.Var σ))
  congr 1; swap; simp
  rw [Ideal.map_sup]; congr 1
  · rw [Factor.Mark.product, Factor.Mark.product, ← Ideal.mapHom_apply, map_list_prod, List.map_map, List.map_map]; congr 2; funext p
    simp only [Function.comp, Ideal.mapHom_apply, Ideal.map_pow, Ideal.map_span, Nat.cast_mul, mul_comm _ p.2, mul_assoc]
    congr 2; refine (Set.image_inter_preimage ..).symm.trans (congrArg _ (Set.sep_ext_iff.2 fun _ _ => exists_congr fun _ => ⟨.of_map σ.injective, (·.map _)⟩))
  · simp [Ideal.map_span, Set.image_image, MvPolynomial.map_map, Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom Qbar)]

variable (S) in
def onBlock (σ : Qbar ≃+* Qbar) (k : S.ι) := if S.moving k then σ else .refl _

theorem ideal_move (σ : Qbar ≃+* Qbar) (q u : ℕ) (k f) : MvPolynomial.map (onBlock S σ k).toRingHom f ∈ (m.move σ q k).ideal (S.units u k) ↔ f ∈ (m k).ideal (S.units (q * u) k) := by
  unfold onBlock Blocks.Mark.move Blocks.units; split_ifs; exacts [ideal_conj .., by simp [MvPolynomial.map_id]]

end Arakelov.Eigen
