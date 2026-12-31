import GaussianModel.FormsAsCovers.Period.GenericModules.Jets
import GaussianModel.FormsAsCovers.Period.GenericModules.Basic
import GaussianModel.Foundations.Laurent.RichFields.Basic

noncomputable section
namespace FormsAsCovers.Period.Pieces
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub MeasureTheory Filter Topology
open GaussianFoundations.Rules (Thin mass)

section
variable {L L' : Lin} {P : Class L} {x u : Op L} {Q Q' : L.Sub Unit}

theorem exists_opMap (φ : PHom P L') : ∃ F : opsOf P →+* Op L', ∀ a, (F a).graph = φ a.1.graph := by
  have m (a : opsOf P) : P a.1.graph := a.2
  choose F h using fun a : opsOf P => (Op.exists_graph (Γ := φ a.1.graph)).2 <| by
    rw [← φ.map_map _ (m a), ← φ.map_comap _ (m a)]; simp
  refine ⟨.mk' ⟨⟨F, ?_⟩, fun a b => ?_⟩ fun a b => ?_, h⟩ <;> apply Op.graph_inj.1
  · simp [h, Op.graph_one]
  · simp [h, Op.graph_mul, m]
  · have k := P.relProd (m a) (m b)
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, h, Subring.coe_add, Op.graph_add]
    rw [φ.map_relComp P.relOfMat (P.relComp k P.relOfMat), φ.map_relComp k P.relOfMat]; simp [m]

def opMap (φ : PHom P L') : opsOf P →+* Op L' := (exists_opMap φ).choose

@[simp] theorem graph_opMap (φ : PHom P L') (a) : (opMap φ a).graph = φ a.1.graph := (exists_opMap φ).choose_spec a

variable [Ranked L]

theorem rk_graph_inf_le {Y} (h : ∀ v ∈ Y, x (v (.inl ())) = v (.inr ()) → (fun _ => v (.inl ())) ∈ Q) : rk (x.graph ⊓ Y) ≤ rk Q := by
  rw [← rk_map_eq (f := .fst)]
  · exact rk_mono (Lin.Sub.map_le_iff.2 fun v m => by simpa using h v m.2 (mem_graph.1 m.1))
  · intro v m e
    have : v (.inl ()) = 0 := by simpa using congrFun e ()
    ext (_ | _) <;> [exact this; exact (mem_graph.1 m.1).symm.trans (by simp [this])]

theorem keeps_of_rk (h : rk (x.graph ⊓ Q.pow _) = rk Q) : Keeps x Q :=
  img_le_iff.2 <| inf_eq_left.1 <| eq_of_le_of_rk_le inf_le_left <| h.ge.trans <| rk_graph_inf_le fun v m e =>
    ⟨mem_pow.1 m _, mem_pre.2 (e ▸ mem_pow.1 m _)⟩

end

variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] {φ : Z → ℝ}

namespace Band
variable (b : Band c)

abbrev Fun : Subring (Op L) := opsOf (c.Alg ⊓ On (.range b.spare))

theorem le_off : c.Alg ⊓ On (.range b.spare) ≤ Off b.toFrame := fun _ _ _ h => ⟨h.1, On.mono h.2 (Set.range_subset_iff.2 b.spare_notMem_sites)⟩

def slow : b.Fun →+* Op L := opMap (b.jets.toPHom.restrict fun _ _ _ h => b.closure_good (b.le_off h))

def fast (σ : Z) : b.Fun →+* Op L := opMap ((c.tr σ).toPHom.restrict fun _ _ _ h => h.1)

variable [PurePlaces c] [GraphHeights c] [GraphBoxes c]

end Band
end FormsAsCovers.Period.Pieces
