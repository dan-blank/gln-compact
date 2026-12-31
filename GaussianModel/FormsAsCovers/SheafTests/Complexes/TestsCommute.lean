import GaussianModel.FormsAsCovers.SheafTests.Main

noncomputable section
namespace FormsAsCovers.Tests
open Filter Topology Space Sheaves
variable {P ι Λ Λ' : Type} [PseudoMetricSpace Λ] [PseudoMetricSpace Λ'] {k k' : ℕ} {Y : Space P} {B : P → ℝ}

section
variable {l : Filter ι} {V : Submodule ℝ (P → ℝ)} {S : ι → Sheaves P} {T : Sheaves P}

variable (V S T) in
structure Alike : Prop where
  const (i) : (S i).C = T.C
  left (i) : V ≤ (S i).Div
  right : V ≤ T.Div

variable (l V) in
def Converges (χ : ∀ i, (S i).Ob → ℝ) (M : ∀ i, (S i).Ob) (χ' : T.Ob → ℝ) (N : T.Ob) : Prop :=
  ∀ u ∈ V, Tendsto (fun i => χ i ((S i).twist u (M i))) l (𝓝 (χ' (T.twist u N)))

variable (l V S T) in
def matched : Subalgebra ℝ ((∀ i, (S i).Ring) × T.Ring) where
  carrier := {x | ∀ ⦃χ M χ' N⦄, Converges l V χ M χ' N → Converges l V (fun i => (S i).act (x.1 i) (χ i)) M (T.act x.2 χ') N}
  mul_mem' a b _ _ _ _ h := by simpa using a (b h)
  add_mem' a b _ _ _ _ h u m := by simpa using (a h u m).add (b h u m)
  algebraMap_mem' c _ _ _ _ h u m := by
    simpa only [Prod.algebraMap_apply, Pi.algebraMap_apply, AlgHom.commutes, Module.algebraMap_end_apply, Pi.smul_apply] using (h u m).const_smul c

theorem Alike.op (a : Alike V S T) {ζ : Poly P} (z : ζ ∈ MvPolynomial.supported ℝ V) {χ M χ' N} (h : Converges l V χ M χ' N) :
    Tendsto (fun i => (S i).op ζ (χ i) (M i)) l (𝓝 (T.op ζ χ' N)) := by
  suffices _ ≤ (matched l V S T).comap ((AlgHom.pi fun i => MvPolynomial.aeval (S i).log).prod (MvPolynomial.aeval T.log)) by
    simpa [twist_zero, op_apply] using this z h 0 V.zero_mem
  refine Algebra.adjoin_le (Set.image_subset_iff.2 fun v m => ?_)
  replace m := V.neg_mem m
  have s : (fun i => (S i).shift (-v), T.shift (-v)) ∈ matched l V S T := fun χ M χ' N h u n => by
    simpa only [act_shift (a.left _ m), act_shift (a.right m), T.twist_add (a.right m) (a.right n), (S _).twist_add (a.left _ m) (a.left _ n)] using
      h _ (add_mem m n)
  replace s := sub_mem (one_mem _) s
  have := mul_mem s (Algebra.adjoin_le (Set.singleton_subset_iff.2 s) (Polynomial.aeval_mem_adjoin_singleton ℝ _ (p := (exists_logPoly (2 * T.C)).choose)))
  refine (Subalgebra.mem_comap ..).2 ?_
  convert this using 1
  refine Prod.ext (funext fun i => ?_) ?_ <;> simp [log, todd, a.const, Polynomial.aeval_prod_apply, Polynomial.aeval_pi_apply]

variable (π : Patch Y k Λ) {w : Weight Λ}

end

structure IsFunctor (V : Submodule ℝ (P → ℝ)) {S T : Sheaves P} (F : S.Ob → T.Ob) : Prop where
  alike : Alike V (fun _ : Unit => S) T
  ext {A B C} : S.Ext A B C → T.Ext (F A) (F B) (F C)
  twist {u} : u ∈ V → ∀ M, F (S.twist u M) = T.twist u (F M)
  liesOn {D M} : S.LiesOn D M → T.LiesOn D (F M)

namespace Patch
variable {π : Patch Y k Λ}

theorem IsFar.comp {V} {S T : Sheaves P} {F : S.Ob → T.Ob} {w χ t} (h : π.IsFar T w B χ t) (f : IsFunctor V F)
    (z : ∀ i j, π.form w i j ∈ MvPolynomial.supported ℝ V) : π.IsFar S w B (χ ∘ F) (t ∘ F) where
  additive _ _ _ e a b c := h.1 (f.ext e) (f.liesOn a) (f.liesOn b) (f.liesOn c)
  cycle {i j M} a b := (h.cycle (f.liesOn a) (f.liesOn b)).trans <| .symm <| tendsto_const_nhds_iff.1 <|
    f.alike.op (l := ⊤) (χ := fun _ => χ ∘ F) (M := fun _ => M) (z i j) fun u m => by simp [f.twist m]
  main := h.main.imp fun _ z _ a => z _ (f.liesOn a)

end Patch
end FormsAsCovers.Tests
