import GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.Adeles
import GaussianModel.SteinbergRankThree.Shimura.WeilGroup.Defs

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Motives
open GaussianFoundations.Ideles (Idele)

variable [Datum] {Z : Flow} {p : ℕ} [Fact p.Prime]

def CMPoint.setoid : Setoid (Gt × Special) where
  r a b := ∃ δ, a.1 = b.1 * toGt δ ∧ δ • a.2 = b.2
  iseqv := ⟨fun _ => ⟨1, by simp⟩, fun ⟨δ, a, b⟩ => ⟨δ⁻¹, by simp [a, ← b]⟩,
    fun ⟨δ, a, b⟩ ⟨ε, c, d⟩ => ⟨ε * δ, by simp [a, c, mul_assoc], by rw [mul_smul, b, d]⟩⟩

def CMPoint : Type := Quotient CMPoint.setoid

instance : MulAction Gt CMPoint where
  smul g := Quotient.map (sa := CMPoint.setoid) (sb := CMPoint.setoid) (fun a => (g * a.1, a.2)) fun _ _ ⟨δ, a, b⟩ => ⟨δ, by simp [a, mul_assoc], b⟩
  one_smul := Quotient.ind fun a => Quotient.sound ⟨1, by simp⟩
  mul_smul g h := Quotient.ind fun a => Quotient.sound ⟨1, by simp [mul_assoc]⟩

namespace Weil
variable (W : Weil Z)

def pairs : Subgroup (Z × Addrˣ) :=
  (((W.artin embE).rel.comap (.prodMap (.id Z) (QuotientGroup.mk' _))).map (.prodMap (.id Z) (Units.map (Away.proj lam).toMonoidHom))).comap
    (.prodMap (.id Z) unitReducedNorm₂)

theorem mem_pairs {z : Z} {h : Addrˣ} :
    (z, h) ∈ W.pairs ↔ ∃ t : Idele E, (z, (t : Ideles.Class E)) ∈ (W.artin embE).rel ∧ Away.proj lam t = reducedNorm₂ h.1 := by
  simp [pairs, Units.ext_iff]

variable {W} {H : Subgroup Z}

end Weil
end SteinbergRankThree
