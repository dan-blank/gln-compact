import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part20
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Filter ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative Finset
open ProPGrothendieck.CurveTowers.A.P (Su)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' : Y.Q →* Multiplicative ℤ_[p]} {e : El T} {α : ℕ → Qb p} {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}
  {ι : ℕ → T.KK →ₐ[Qb p] Ω} {f g : ℕ → T.KK} {k l : L.K} {d : Y.Q}
theorem tower_action_algebraMap (d : Y.Q) (c : Qb p) : T.af d (algebraMap _ _ c) = algebraMap _ _ c := T.lin.1 d c
theorem tower_mem_fixedField_iff₂ {U : Subgroup Y.Q} {x : T.KK} : x ∈ fx (Qb p) T.af U ↔ ∀ d ∈ U, T.af d x = x := by
  refine ⟨fun h d hd => ?_, fun h => IntermediateField.subset_adjoin _ _ h⟩
  induction h using IntermediateField.adjoin_induction with
  | mem x hx => exact hx d hd
  | algebraMap c => exact tower_action_algebraMap d c
  | add x y _ _ h h' => rw [map_add, h, h']
  | inv x _ h => rw [map_inv₀, h]
  | mul x y _ _ h h' => rw [map_mul, h, h']
variable (ab : IsUnramifiedClassBasis T t t') (ok : e.EllipticSubgroupCondition (t.ker ⊓ t'.ker))
include ab ok
omit ab ok
end ProPGrothendieck.CurveTowers.U.M
