import Reciprocity.FontaineMazur.FineMarks.ApproximateSubgroup.SharpApproximateSubgroup
import Reciprocity.FontaineMazur.FineMarks.CrudeSubgroups.Existence

open CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open scoped RealInnerProductSpace

namespace FontaineMazurTheory.Local.Lattice.Sharp

variable {I J : Type*} {S : Scale I} {P : I → Points} {β : ∀ i, (P i).Pairing} [∀ i, (β i).IsLocal] {A B : I → Type}
  [∀ i, AddCommGroup (A i)] [∀ i, Finite (A i)] [∀ i, AddCommGroup (B i)] [∀ i, Finite (B i)]
  {a a' b b' : ∀ i, (P i).Point (A i)} {c : ∀ i, (P i).Point (B i)}

theorem sum (h : S.IsSharp a) (k : S.IsSharp c) : S.IsSharp fun i => (P i).sum (a i) (c i) :=
  ⟨h.isCrudeSubgroup.sum k.isCrudeSubgroup, (h.small.add k.small).mono fun i => by rw [Points.mass_sum, Points.norm_sum_sq]; linarith⟩

theorem pull {T : Scale J} (h : S.IsSharp a) (p : J → I) (hp : ∀ {f}, S.Small f → T.Small fun j => f (p j)) :
    T.IsSharp fun j => a (p j) := ⟨h.isCrudeSubgroup.pull p hp, hp h.small⟩

variable [S.Moderate A] [S.Moderate B]

theorem near (h : S.IsSharp a) (k : S.Short fun i => dist (a i) (b i)) : S.IsSharp b :=
  ⟨h.isCrudeSubgroup.near k, (h.small.add (k.small_mass.add (k.small_norm_sq (h.isCrudeSubgroup.near k).bounded_norm_sq))).mono fun i => by
    grw [← le_abs_self, ← le_abs_self]; linarith⟩

theorem group_le_iff (h : S.IsSharp a) (k : S.IsCrudeSubgroup₂ b) (E : Elements S β) :
    E.group a ≤ E.group b ↔ (E.value fun i => -(P i).mass (a i) - (β i).pair (a i) (b i)) ≤ 0 := by
  have := h.isCrudeSubgroup
  rw [Ruler.value_sub, Ruler.value_neg, ← E.dim_group, ← h.dim_inf, sub_nonpos]
  exact ⟨fun le => by rw [inf_of_le_left le], fun le => inf_eq_left.1 (E.eq_of_le_of_dim_le inf_le_left le)⟩

theorem le_group_iff (h : S.IsSharp a) (k : S.IsCrudeSubgroup₂ b) (E : Elements S β) :
    E.group b ≤ E.group a ↔ (E.value fun i => -(P i).mass (b i) - (β i).pair (a i) (b i)) ≤ 0 := by
  have := h.isCrudeSubgroup
  rw [Ruler.value_sub, Ruler.value_neg, ← E.dim_group, ← h.dim_inf, sub_nonpos]
  exact ⟨fun le => by rw [inf_of_le_right le], fun le => inf_eq_right.1 (E.eq_of_le_of_dim_le inf_le_right le)⟩

theorem small_of_group_le (h : S.IsSharp a) (k : S.IsCrudeSubgroup₂ b) (le : ∀ E : Elements S β, E.group a ≤ E.group b) :
    S.Small fun i => -(P i).mass (a i) - (β i).pair (a i) (b i) := small_of_elements β fun E => (group_le_iff h k E).1 (le E)

theorem group_le (h : S.IsSharp a) (k : S.IsCrudeSubgroup₂ b) (le : S.Small fun i => -(P i).mass (a i) - ⟪a i, b i⟫) (E : Elements S β) :
    E.group a ≤ E.group b := (group_le_iff h k E).2 (E.value_nonpos (le.mono fun i => by grw [(β i).inner_le_pair]))

theorem le_group (h : S.IsSharp a) (k : S.IsCrudeSubgroup₂ b) (le : S.Small fun i => -(P i).mass (b i) - ⟪a i, b i⟫) (E : Elements S β) :
    E.group b ≤ E.group a := (le_group_iff h k E).2 (E.value_nonpos (le.mono fun i => by grw [(β i).inner_le_pair]))

variable (ha : S.IsSharp a) (hb : S.IsSharp b) (compl : S.Short fun i => dist (a' i ∔ b' i) ((P i).neg _))

include ha hb compl

omit compl

end FontaineMazurTheory.Local.Lattice.Sharp
