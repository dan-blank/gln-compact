import GaussianModel.SteinbergRankThree.Line.Sites.Discs

noncomputable section
namespace SteinbergRankThree.Line.Embedding
open GaussianFoundations.Ideles Filter Topology WithZero
variable {K : Type} [Field K] [NumberField K] {v : Place K} {E : Type} [NormedField E]

def Circle (_ : Embedding v E) : Type := (((v.valuation K).toMonoidHom.comp (Units.coeHom K)).ker : Subgroup Kˣ)
deriving CommGroup

variable {F : Embedding v E}

instance : TopologicalSpace F.Circle := ⊥
instance : DiscreteTopology F.Circle := ⟨rfl⟩
instance : DecidableEq F.Circle := Classical.decEq _

def Circle.rat : F.Circle →* Kˣ := Subgroup.subtype _
def Circle.idele : F.Circle →* (Away v)ˣ := (principal v).comp Circle.rat

theorem Circle.ext {f g : F.Circle} (h : f.rat.1 = g.rat.1) : f = g := Subtype.ext (Units.ext h)

instance : Countable F.Circle := have := countable K; Function.Injective.countable fun _ _ => Circle.ext
instance : DistribMulAction F.Circle (Away v) := .compHom _ Circle.idele
instance : SMul F.Circle (Away v) := (inferInstance : DistribMulAction F.Circle (Away v)).toSMul
instance : DistribMulAction F.Circle K := .compHom _ Circle.rat
instance : SMul F.Circle K := (inferInstance : DistribMulAction F.Circle K).toSMul
instance : ContinuousSMul F.Circle (Away v) := ⟨((continuous_of_discreteTopology (f := Circle.idele)).comp continuous_fst).smul continuous_snd⟩

namespace Circle
variable (f : F.Circle) {r : ℤ} {a : K}

theorem smul_def (u : Away v) : f • u = f.idele • u := rfl
theorem smul_site (a : K) : f • a = f.rat.1 * a := rfl
theorem smul_eq_mul (u : Away v) : f • u = addr v f.rat * u := rfl
theorem addr_smul (a) : addr v (f • a) = f • addr v a := addr_mulVec _ _
theorem idele_smul_comm (t : (Away v)ˣ) (u : Away v) : t • f • u = f • t • u := mul_left_comm t.1 f.idele.1 u
@[simp] theorem valuation_rat : v.valuation K f.rat = 1 := f.2

instance : FaithfulSMul F.Circle (Away v) := ⟨fun h => ext (addr_injective (v := v) (by simpa only [smul_eq_mul, mul_one] using h 1))⟩

def mult : F.Circle →* E := F.pos.toMonoidHom.comp ((Units.coeHom K).comp rat)

theorem pos_smul (a) : F.pos (f • a) = f.mult * F.pos a := map_mul F.pos f.rat.1 a
@[simp] theorem norm_mult : ‖f.mult‖ = 1 := (F.norm_eq (r := 0) f.valuation_rat).trans (zpow_zero _)
@[simp] theorem smul_mem_disc : f • a ∈ disc v r ↔ a ∈ disc v r := by simp [mem_disc, smul_site]

end Circle
end SteinbergRankThree.Line.Embedding
