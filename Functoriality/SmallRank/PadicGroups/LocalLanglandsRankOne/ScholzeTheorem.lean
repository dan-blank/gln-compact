import Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.TateZetaIntegrals
import Functoriality.SmallRank.TraceFormula.UnitaryComparison.HighestWeightVectors
import Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SupercuspidalParameters
open scoped NumberField Classical Topology
open WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory SymmetricPowerDeduction.Loc Matrix AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Loc
variable {x : Pt} {ω χ χ' : x.Kˣ →* ℂˣ} {ρ ρ' : Rp (GLv (Fin 1) x.v)}
def IsCharacterOfDet (ρ : Rp (GLv (Fin 1) x.v)) (χ : x.Kˣ →* ℂˣ) : Prop := ∀ g y, ρ.π g y = (χ (dt g) : ℂ) • y
theorem dt_scalar (z : x.Kˣ) : dt (GeneralLinearGroup.scalar (Fin 1) z) = z := Units.ext (by simp [GeneralLinearGroup.scalar])
theorem sc_of (i : IsIsomorphicRep (chr x χ) ρ) : IsCharacterOfDet ρ χ := fun g y => by
  obtain ⟨e, h⟩ := i
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [← h, ← map_smul]; rfl
theorem IsCharacterOfDet.uniq (g : ρ.Good) (a : IsCharacterOfDet ρ χ) (b : IsCharacterOfDet ρ χ') : χ = χ' := MonoidHom.ext fun z => by
  obtain ⟨y, y0⟩ := @exists_ne _ g.2.1 0
  have := (a (GeneralLinearGroup.scalar _ z) y).symm.trans (b _ y)
  rw [dt_scalar] at this
  exact Units.ext (smul_left_injective ℂ y0 this)
def ch1 (ρ : Rp (GLv (Fin 1) x.v)) : x.Kˣ →* ℂˣ := Classical.epsilon fun χ => Continuous χ ∧ IsIsomorphicRep (chr x χ) ρ
theorem ch1_spec (g : ρ.Good) : Continuous (ch1 ρ) ∧ IsIsomorphicRep (chr x (ch1 ρ)) ρ := Classical.epsilon_spec (Ld.exists_iso_character_twist_of_gl_one g)
theorem ch1_eq (g : ρ.Good) (a : IsCharacterOfDet ρ χ) : ch1 ρ = χ := (sc_of (ch1_spec g).2).uniq g a
def s1 (ρ : Rp (GLv (Fin 1) x.v)) : x.W →* Mat 1 ℂ :=
  (scalar (Fin 1) : ℂ →+* _).toMonoidHom.comp ((Units.coeHom ℂ).comp ((ch1 ρ).comp (weilReciprocityMap x)))
theorem chQ_mul : chQ x (χ * χ') = chQ x χ * chQ x χ' := (subgroupExtendByZero_mul _ _).symm ▸ congrArg subgroupExtendByZero₃ (funext fun w => by simp)
theorem sc_chr (k : Continuous χ) : SC (chr x χ) :=
  ⟨one_pos, ZelevinskyClassification.good_charTwist Lc.good_triv k, fun c ⟨b, hb⟩ => absurd (Subsingleton.elim c b) hb.ne⟩
end LocalCoefficients.Loc
