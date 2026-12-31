import AnabelianGeometry.Foundations.Valuations.TraceAtPlace.MultiplicationMatrices
import AnabelianGeometry.Foundations.Adeles.LevelNorm.Residues

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem finrank_eq_one_of_algebraMap_surjective {k k1 : Type} [Field k] [Field k1] [Algebra k k1]
    (hs : Function.Surjective (algebraMap k k1)) : Module.finrank k k1 = 1 := by
  have e : k ≃ₗ[k] k1 := LinearEquiv.ofBijective (Algebra.linearMap k k1)
    ⟨(algebraMap k k1).injective, hs⟩
  rw [← e.finrank_eq, Module.finrank_self]

theorem finrank_eq_finrank_of_algebraMap_surjective {k k1 L : Type} [Field k] [Field k1] [Field L] [Algebra k k1] [Algebra k1 L]
    [Algebra k L] [IsScalarTower k k1 L]
    (hs : Function.Surjective (algebraMap k k1)) :
    Module.finrank k L = Module.finrank k1 L := by
  rw [← Module.finrank_mul_finrank k k1 L, finrank_eq_one_of_algebraMap_surjective hs, one_mul]
