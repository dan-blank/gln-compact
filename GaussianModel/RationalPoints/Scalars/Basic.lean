import GaussianModel.RationalPoints.Scalars.Matrix
import GaussianModel.Foundations.Slopes.MorphismSlopes

noncomputable section
namespace GaussianFoundations
open Lin.Sub Lin.Map Points Filter Topology
variable {k : Type} [Field k] {ι κ : Type} [Finite ι] [Finite κ] {L : Lin} [Module k L.M] [Linear k L] [Ranked L]

section
variable (f : Matrix κ ι k) (X X' : L.Sub ι) (Y Y' : L.Sub κ)

@[simp] theorem rk_scalar (a : k) : rk (scalar L a) = 1 := by rw [← graph_ofScalar, rk_graph]; simp
theorem rk_kexact : rk (X ⊓ scalarKer f) + rk (X.scalarMap₂ f) = rk X := by simpa using (ofMatrix f).rk_exact X
theorem rk_scalarKer_add : rk (scalarKer f : L.Sub ι) + rk (scalarMap₂ f ⊤ : L.Sub κ) = Nat.card ι := by simpa using rk_kexact f (⊤ : L.Sub ι)
theorem rk_scalarMap_eq_exc_scalarKer : rk (X.scalarMap₂ f) = exc X (scalarKer f) := by simpa using (ofMatrix f).rk_image X
theorem rank_scalarMap_le : rk (X.scalarMap₂ f) ≤ rk X := by simpa using (ofMatrix f).rk_image_le X
theorem rk_kcomap : rk (Y.scalarComap f) = Nat.card ι - exc (scalarMap₂ f ⊤) Y := by simpa using (ofMatrix f).rk_preimage Y
theorem excess_scalarComap_le : exc (Y.scalarComap f) (Y'.scalarComap f) ≤ exc Y Y' := by simpa using (ofMatrix f).excess_preimage_le₄ Y Y'
theorem dist_scalarMap_le : dist (X.scalarMap₂ f) (X'.scalarMap₂ f) ≤ dist X X' := by simpa using (ofMatrix f).dist_image_le X X'
theorem dist_kcomap_le : dist (Y.scalarComap f) (Y'.scalarComap f) ≤ dist Y Y' := by simpa using (ofMatrix f).dist_preimage_le Y Y'

theorem excess_scalarMap_eq_excess_scalarComap : exc (X.scalarMap₂ f) Y = exc X (Y.scalarComap f) := by
  have := rk_kexact f (X ⊓ Y.scalarComap f)
  rw [scalarMap_inf_scalarComap, inf_assoc, inf_eq_right.2 (scalarComap_mono f bot_le)] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_kexact f X]

@[fun_prop] theorem Lin.Sub.continuous_scalarMap : Continuous (scalarMap₂ (L := L) f) := (LipschitzWith.mk_one (dist_scalarMap_le f)).continuous
@[fun_prop] theorem Lin.Sub.continuous_scalarComap : Continuous (scalarComap (L := L) f) := (LipschitzWith.mk_one (dist_kcomap_le f)).continuous

end

variable {X X' : L.Sub ι} {Y Y' : L.Sub κ}

theorem rank_scalarMap_eq_of_injOn {f : Matrix κ ι k} (h : ∀ x ∈ X, act f x = 0 → x = 0) : rk (X.scalarMap₂ f) = rk X := by
  simpa [show X ⊓ scalarKer f = ⊥ from le_bot_iff.1 fun x m => h x m.1 m.2] using rk_kexact f X

variable [Degrees L] [(Neutral : Class L).HasScalars k] (f : Matrix κ ι k)

instance (priority := 100) : (Bdl : Class L).HasScalars k := Class.HasScalars.mono inferInstance neutral_class_le_bdl

theorem neutral_ofMatrix : Neutral (ofMatrix (L := L) f).graph := Neutral.hasMap_ofMatrix f

theorem ht_kfibre (h : Bdl X) (h' : Bdl Y) : ht (X ⊓ Y.scalarComap f) + ht (X.scalarMap₂ f ⊔ Y) ≤ ht X + ht Y := by
  simpa using Lin.Map.ht_fibre (neutral_ofMatrix f) h h'
theorem ht_kexact (h : Bdl X) : ht (X ⊓ scalarKer f) + ht (X.scalarMap₂ f) ≤ ht X := by simpa using ht_kfibre f h Bdl.bot
theorem ht_scalarMap_le (h : Bdl X) : ht (X.scalarMap₂ f) ≤ ht X := by linarith [ht_kexact f h, ht_nonneg (X := X ⊓ scalarKer f) (by in_class)]
theorem ht_kcomap_le (h : Bdl Y) : ht (Y.scalarComap f) ≤ ht Y := by
  have := ht_kfibre f Bdl.top h
  rw [top_inf_eq, ht_top] at this; linarith [ht_nonneg (X := scalarMap₂ f ⊤ ⊔ Y) (by in_class)]

variable {f}

end GaussianFoundations
