import GaussianModel.FormsAsCovers.Bounds.Base.Transversality
import GaussianModel.FormsAsCovers.Bounds.Base.ModuleDifference
import GaussianModel.Foundations.Places.Values

noncomputable section
namespace FormsAsCovers.Bound.Base
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub FormsAsCovers.Tuples
open GaussianFoundations.Galois (SubField)

section
variable {L : Lin} [Tensor L] {k : SubField L} (F : SubField L) (E : Set (Point k)) {x : Op L}

def localRing : Subring (Op L) := opsOf F.toClass ⊓ ⨅ p ∈ E, integers p.val

variable {F E}

theorem mem_localRing : x ∈ localRing F E ↔ F x.graph ∧ ∀ p ∈ E, x ∈ integers p.val := by simp only [localRing, Subring.mem_inf, Subring.mem_iInf]; rfl

theorem const_mem (le : k ≤ F) (h : k x.graph) : x ∈ localRing F E := mem_localRing.2 ⟨le h, fun p _ => p.mem h⟩

theorem isUnit_of_mul {y : Op L} (h : IsUnit (x * y)) : IsUnit x := isUnit_of_ker <| rk_eq_zero.1 <| by
  rw [Op.rk_ker, ← Op.rk_range, top_unique ((Op.range_eq_top.2 (Op.isUnit_iff_bijective.1 h).2).ge.trans Op.range_mul_le)]; simp

theorem inv_mem {u : (Op L)ˣ} (h : F u.1.graph) : F u⁻¹.1.graph := by rw [Op.graph_of_inverse u.mul_inv u.inv_mul]; exact F.relSymm h

variable [Complete L] (rich : k.Rich) (le : k ≤ F) (s : k.Swaps F)
include rich le

include s

theorem exists_const (m : F x.graph) : ∃ q : Op L, k q.graph ∧ ∃ z ∈ localRing F E, (q - x) * z = 1 := by
  obtain ⟨q, c, t⟩ := exists_transverse rich le s m (by simp)
  have u : IsUnit (q - x) := isUnit_of_ker <| bot_unique fun v m => unit_fun_eq.2 <|
    congrFun ((t (.generic k)).le (x := Sum.elim (fun _ => v ()) fun _ => x (v ()))
      ⟨mem_graph.2 rfl, mem_graph.2 (sub_eq_zero.1 (Op.mem_ker.1 m))⟩) (.inl ())
  exact ⟨q, c, ↑u.unit⁻¹, mem_localRing.2 ⟨inv_mem ((opsOf F.toClass).sub_mem (le c) m), fun p _ => inverse_mem (p.has c) u.mul_val_inv (t p)⟩, u.mul_val_inv⟩

end

end FormsAsCovers.Bound.Base
