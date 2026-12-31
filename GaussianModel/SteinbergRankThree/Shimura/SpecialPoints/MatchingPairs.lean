import GaussianModel.SteinbergRankThree.Shimura.Defs
import GaussianModel.SteinbergRankThree.ArithmeticGroup.LocalNorms
import GaussianModel.SteinbergRankThree.ArithmeticGroup.HasseSchilling
import Mathlib.FieldTheory.Galois.Infinite

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Motives Filter Topology Special
open GaussianFoundations.Ideles (Idele atFin)

variable {Z : Flow} {W : Weil Z} {z : Z} {F : Type} [Field F] [NumberField F]

variable [Datum] {h : Addrˣ}

namespace Weil

@[simp] theorem one_mem_pairs : (1, h) ∈ W.pairs ↔ h ∈ Gt := by
  rw [mem_pairs]
  refine ⟨fun ⟨t, r, e⟩ => ?_, fun ⟨δ, e⟩ => ⟨Ideles.diag (Units.map divisionReducedNorm δ), ?_, by simpa using congrArg Units.val e⟩⟩
  · obtain ⟨a, rfl⟩ := (QuotientGroup.eq_one_iff _).1 ((W.artin embE).eq_one r)
    exact mem_Gt_iff_reducedNorm.2 ⟨a, e.symm⟩
  · rw [show (Ideles.diag (Units.map divisionReducedNorm δ) : Ideles.Class E) = 1 from (QuotientGroup.eq_one_iff _).2 ⟨_, rfl⟩]; exact one_mem _

instance normal_group : (W.artin embE).group.Normal where
  conj_mem z m g := W.mem_group.2 fun a => by
    let := embE.toAlgebra
    have e : embE _ = W.gal g⁻¹ (embE a) := (W.gal g⁻¹).restrictNormal_commutes E a
    rw [map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← e, W.mem_group.1 m, e]; simp

end Weil
end SteinbergRankThree
