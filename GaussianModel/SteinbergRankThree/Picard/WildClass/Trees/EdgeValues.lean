import GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.StepProfileDiagonal

noncomputable section

namespace SteinbergRankThree.Picard.Wild.TestTree

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Bundles Function Finset Equiv
open scoped Classical Pointwise

variable [Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] {ι κ κ' : Type} {𝒯 : TestTree K} {j : SitedFieldEmbedding K Ω}
  (𝒱 : 𝒯.Values j) {π a a' b b' : Perm Site} {I : Finset (Curve 𝒯.B)}

theorem smul_curve (k : ∀ x ∈ 𝒯.B, π (b x) = b' x) (s) : π • 𝒯.curve b s = 𝒯.curve b' s := Curve.ext (Embedding.ext fun x => k x x.2) rfl

@[simp] theorem V_curve (g s) : 𝒯.V (𝒯.curve g s) = perm g 𝒯.W.source.space := by rw [curve, 𝒯.V_smul, V_eq]

variable (𝒯) in
def size (s : ℤˣ) : ℝ := 𝒯.ν {𝒯.curve 1 s} 𝒯.W.source.space

def value (F : Framing K) (g : Perm Site) (s : ℤˣ) (S : Set Gt) : Ω.Sub Unit :=
  letI P := edge F (𝒯.W.copy g) (𝒯.profile S); if 𝒯.Mem {𝒯.curve g s} P then 𝒱.Φ {𝒯.curve g s} P else ⊤

@[simp] theorem value_copy_one (F : Framing K) : value 𝒱 (F.copy 1) = value 𝒱 F := by unfold value; simp

theorem perm_value {F : Framing K} (h : ∀ x ∈ F.source.sites, π (a x) = a' x) (k : ∀ x ∈ 𝒯.B, π (b x) = b' x) (s S) :
    perm π (value 𝒱 (F.copy a) b s S) = value 𝒱 (F.copy a') b' s S := by
  have e {I P} : 𝒯.Mem (π • I) (perm π P) ↔ 𝒯.Mem I P := ⟨fun h => by simpa using (𝒯.copy π⁻¹ h).1, fun h => (𝒯.copy π h).1⟩
  simp only [value, ← perm_edge F 𝒯.W h fun x m => k x (𝒯.subset m), ← smul_curve k, ← smul_finset_singleton, e]
  split
  exacts [(𝒱.copy π ‹_›).symm, by simp]

theorem perm_value_of_fix {F : Framing K} (h : ∀ x ∈ F.source.sites, π x = x) (k : ∀ x ∈ 𝒯.B, π (b x) = b' x) (s S) :
    perm π (value 𝒱 F b s S) = value 𝒱 F b' s S := by simpa using perm_value 𝒱 (a := 1) (a' := 1) h k s S

theorem on_value (F) (g : Perm Site) (s S) : On (F.source.sites ∪ g '' 𝒯.B) (value 𝒱 F g s S) := (on_iff (F.source.countable.union (𝒯.countable.image _))).2 fun _ h =>
  perm_value_of_fix 𝒱 (fun x m => h x (.inl m)) (fun x m => h _ (.inr ⟨x, m, rfl⟩)) ..

namespace Star.Tree

variable [Fintype ι] [Fintype κ] {X : 𝒯.Star ι} (T : X.Tree κ) (s : κ → ℤˣ) {P Q : K.Sub Unit} {S : Set Gt}

@[simp] def comap (e : κ' → κ) (i : Injective e) : X.Tree κ' where
  up a := T.up (e a)
  copy a := T.copy (e a)
  S a := T.S (e a)
  measurable _ := T.measurable _
  bounded _ := T.bounded _
  sparse _ := T.sparse _
  root_apart _ := T.root_apart _
  leaf_apart _ _ := T.leaf_apart ..
  apart _ _ n := T.apart (i.ne n)
  wide a := (T.wide a).trans' <| by
    have := 𝒯.C_pos
    gcongr; exact Nat.card_le_card_of_injective (Subtype.map e fun _ => id) (Subtype.map_injective _ i)

@[simp] def part (S : κ → Set Gt) (m : ∀ a, MeasurableSet (S a)) (l : ∀ a, S a ⊆ T.S a) : X.Tree κ :=
  { T with
    S, measurable := m
    bounded a := (T.bounded a).closure_of_subset ((l a).trans subset_closure)
    sparse a := (T.sparse a).mono le_rfl (l a) }

variable (h : 𝒯.Lattices)
include h

end Star.Tree

end SteinbergRankThree.Picard.Wild.TestTree
