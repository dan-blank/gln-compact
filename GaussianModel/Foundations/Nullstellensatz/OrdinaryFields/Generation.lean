import GaussianModel.Foundations.Statement.Nullstellensatz.Hensel
import GaussianModel.Foundations.Lines.PolynomialModel.TensorPower
import GaussianModel.Foundations.Flag.CompleteLattice
import GaussianModel.Foundations.Nullstellensatz.OrdinaryFields.Numbers
import GaussianModel.Foundations.Nullstellensatz.Shadow.Defs

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Ordinary
open Galois Lin.Sub Filter Topology Function
open Laurent (Op)
open Lines.Example (lin mod Local slice exists_local)

variable {F : Type} [Field F] {B ι : Type} [Finite B] [Nontrivial B] [Finite ι] {K L : Lin} [Tensor K] [Tensor L] {s : Site} {S : Finset Site}

omit [Finite B] [Nontrivial B] in
theorem within_update (s : Site) : Lines.Example.Within {s} fun (b : B) η => update η s b := fun _ _ _ => by simp [Finset.piecewise_singleton]

def basis (s : Site) : (lin F B).Sub (B ⊕ Unit) := (within_update s).graph F

omit [Nontrivial B] in
theorem isPacking_basis (s) : IsPacking (basis (F := F) (B := B) s) :=
  (within_update s).isPacking (· s) (by simp) (fun η => ⟨η s, η, by simp⟩) fun b => ⟨(update · s b), by simp⟩

theorem on_basis (s) : On {s} (basis (F := F) (B := B) s) := by simpa using! (within_update (B := B) s).on (K := F)

def scalarMod (a : F) : Submodule F (Lines.Example.Vec F B (Unit ⊕ Unit)) := (a • LinearMap.proj (.inl ())).eqLocus (LinearMap.proj (.inr ()))

omit [Finite B] in
theorem local_scalar (a : F) : Local ∅ (scalarMod (B := B) a) := fun x => by simp [scalarMod, funext_iff]

def scalarOp (a : F) : Op (lin F B) :=
  ⟨DistribSMul.toAddMonoidHom _ a, (local_scalar a).sub, fun v w => (Laurent.unit_fun_eq (v := fun i => a • v i)).symm⟩

variable (F B) in
def scalar : F →+* numbers (lin F B) :=
  .codRestrict (.mk' ⟨⟨scalarOp, Op.ext (one_smul F)⟩, fun a b => Op.ext (mul_smul a b)⟩ fun a b => Op.ext (add_smul a b)) _ fun a => mem_numbers.2 <| by
    convert Local.on (X := (local_scalar (B := B) a).sub) (local_scalar a)
    · simp
    · exact Lin.Sub.ext fun v => Sum.elim_comp_inl_inr v ▸ Op.rel_graph

theorem exists_number (j : SitedFieldEmbedding K L) {a : numbers L} (h : ∃ Y, j Y = a.1.graph) : ∃ b, mapNumbers j b = a := by
  obtain ⟨Y, y⟩ := h
  obtain ⟨b, rfl⟩ := (Op.exists_graph (Γ := Y)).2 ⟨j.eq_iff.1 (by simp [y]), j.eq_iff.1 (by simp [y])⟩
  exact ⟨⟨b, mem_numbers.2 (j.on_iff.1 (y ▸ mem_numbers.1 a.2))⟩, Subtype.ext (Op.graph_inj.1 (by simp [y]))⟩

variable {e : SitedFieldEmbedding (lin F B) K}

variable [Complete K] [Complete L]

structure Plain (e : SitedFieldEmbedding (lin F B) K) : Prop where
  off {ι : Type} [Finite ι] (s : Site) (X : K.Sub ι) : On {s}ᶜ (entries (e (basis s)) X)
  near {ι : Type} [Finite ι] (X : K.Sub ι) : X ∈ closure (Set.range fun S : Finset Site => nearestOn S X)

omit [Complete K] in
theorem Plain.mem (h : Plain e) {M N : Class K} (m : ∀ s, M (e (basis s))) (n : ∀ s, N (e (basis s))) (l : ∀ a : numbers K, M a.1.graph → N a.1.graph)
    {X : K.Sub ι} (o : On S X) (x : M X) : N X := by
  induction S using Finset.induction generalizing ι with
  | empty => exact mem_of_numbers (fun a o => l ⟨a, mem_numbers.2 o⟩) (by simpa using o) x
  | insert s S _ ih =>
    exact mem_of_entries ((isPacking_basis s).hom e.toHom) (n s)
      (ih (On.mono (On.inter (h.off s X) (entries_mem (On.mono (e.on (on_basis s)) (by simp)) o)) (by grind)) (entries_mem (m s) x))

theorem Plain.le (h : Plain e) {M N : SubField K} (m : ∀ s, M (e (basis s))) (n : ∀ s, N (e (basis s))) (l : ∀ a : numbers K, M a.1.graph → N a.1.graph) :
    M ≤ N := by
  intro ι _ X x
  obtain ⟨X, rfl⟩ := M.exists_incl x
  exact closure_minimal (Set.range_subset_iff.2 fun S => h.mem (S := S) m n l (nearestOn_on ..) (by simp [nearestOn_map])) (N.closed ι) (h.near _)

end GaussianFoundations.Nullstellensatz.Ordinary
