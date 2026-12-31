import GaussianModel.RationalPoints.Statement.Theorems
import GaussianModel.RationalPoints.ProfileCalculus.Defs
import GaussianModel.RationalPoints.Curves.HeightPreservingCopies
import GaussianModel.Foundations.Integers.Basic
import GaussianModel.Foundations.Limit.Extensions

noncomputable section
namespace GaussianFoundations.Points.CurveOf
open Filter Topology Integers Galois
variable {k : Type} [Field k] {L : Lin} [World L] [Module k L.M] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} (C : CurveOf k N)
  {ι : Type} [Finite ι] {X : L.Sub ι} {Y : C.L'.Sub ι}

theorem neutral_swaps : (Neutral : Class C.L').HasSwaps := fun g R c f _ _ X ε p =>
  let ⟨θ, G, Y, m, h⟩ := C.swaps g R c f X ε p; ⟨θ, G, Y, C.c.C.neutral m, h⟩

section
variable [Scalars k L]

instance : Scalars k C.L' := ⟨fun a => let ⟨_, g, n, o⟩ := Scalars.graph (L := L) a; ⟨_, C.scalars a g, C.φ.neutral_iff.2 n, C.φ.on_iff.2 o⟩⟩
instance : C.φ.KeepsScalars k := C.φ.toHom.keepsScalars_iff.2 C.scalars
instance : C.c.Equipped k := { mem a := by simpa using C.const (Neutral.scalar a), swaps := C.swaps }

end

theorem field_A (z) : N.field (C.A z) := C.field ▸ fieldOf_self C.A z

theorem alg (h : N.field X) : C.c.Alg (C.φ X) :=
  (fieldOf_le (F := .preimage C.φ.toFieldEmbedding ⟨C.c.Alg, C.c.closed_alg, fun _ _ => C.c.alg_perm.2⟩)).2
    ⟨fun _ _ _ n => C.c.alg_of_const (C.const n), fun z => by have := C.c.alg_code z; rwa [C.code] at this⟩ (C.field.ge h)

theorem tr_φ (h : N.field X) (u) : C.c.tr u (C.φ X) = C.φ (N.act u X) := by
  let T : PartialFieldEmb ⟨C.c.Alg, C.c.closed_alg, fun _ _ => C.c.alg_perm.2⟩ C.L' := ⟨C.c.tr u, fun _ _ _ => C.c.tr_perm ..⟩
  exact fieldOf_ext (T.comp (C.φ.toFieldEmbedding.toPartialFieldEmb N.field) fun _ _ _ => C.alg) (C.φ.toFieldEmbedding.compPartialFieldEmb (N.act u)) C.field.le C.field.le
    (fun n => (C.c.tr_const (C.const n)).trans (congrArg (C.φ ·) (N.act.const u n)).symm)
    (fun z => show C.c.tr u (C.φ _) = C.φ _ by rw [C.act_A, ← C.code, ← C.code, Curve.tr_code]) (C.field.ge h)

instance [Large L] : C.φ.exactCopies.NeBot := C.φ.neBot_exactCopies C.keeps C.neutral_swaps
instance [Large L] : C.φ.copies.NeBot := .mono inferInstance C.φ.exactCopies_le

end GaussianFoundations.Points.CurveOf
